module

public import CQL.ScoreBoundaries.Estimates
public import CQL.ScoreBoundaries.Estimation
public import CQL.Welfare.OnlineObservations
public import CQL.Welfare.MixedRanking
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A feedback rule on the actual finite prefix

The two empirical means use only observations of C up to, but excluding,
the current date. There is no prior contribution in either of those means.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace CQL.ScoreBoundaries
open ConflictingMenus ConflictingMenus.Label OnlineWelfare

variable (κ : Prior Label) (v : Valuation Label)
  (m : ℕ → Menu support) (c : ℕ → Label) (r : ℕ → ℝ)

def sample (w : Menu support) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun j => m j = w ∧ c j = C

def withinMenu (w : Menu support) (n : ℕ) : ℝ :=
  (∑ j ∈ sample m c w n, r j) / ((sample m c w n).card : ℝ)

def ready (n : ℕ) : Prop :=
  0 < (sample m c menuAC n).card ∧ 0 < (sample m c menuBC n).card

open scoped Classical in
def estimate (n : ℕ) (s : Label) : ℝ :=
  if s = C ∧ ready m c n then
    5/8 * withinMenu m c r menuAC n + 3/8 * withinMenu m c r menuBC n
  else learningValuation κ v c r n s

theorem estimate_past {m' : ℕ → Menu support} {c' : ℕ → Label} {r' : ℕ → ℝ} {n : ℕ}
    (hm : ∀ j < n, m j = m' j) (hc : ∀ j < n, c j = c' j) (hr : ∀ j < n, r j = r' j) :
    estimate κ v m c r n = estimate κ v m' c' r' n := by
  have he (w : Menu support) : sample m c w n = sample m' c' w n :=
    Finset.filter_congr fun j hj => by rw [hm j (Finset.mem_range.mp hj), hc j (Finset.mem_range.mp hj)]
  have hw (w : Menu support) : withinMenu m c r w n = withinMenu m' c' r' w n := by
    unfold withinMenu
    rw [he w]
    exact congrArg (· / ((sample m' c' w n).card : ℝ))
      (Finset.sum_congr rfl fun j hj => hr j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  have hd : ready m c n ↔ ready m' c' n := by rw [ready, ready, he, he]
  funext s
  have hv : visitsBefore c n s = visitsBefore c' n s :=
    congrArg Finset.card (Finset.filter_congr fun j hj => by rw [hc j (Finset.mem_range.mp hj)])
  have ht : (∑ j ∈ Finset.range n, visitIndicator c j s * r j) =
      ∑ j ∈ Finset.range n, visitIndicator c' j s * r' j :=
    Finset.sum_congr rfl fun j hj => by
      rw [visitIndicator, visitIndicator, hc j (Finset.mem_range.mp hj), hr j (Finset.mem_range.mp hj)]
  simp only [estimate, hw, learningValuation_eq_sampleAverage, hv, ht]
  by_cases h : s = C ∧ ready m c n
  · rw [ite_eq_left h, ite_eq_left ⟨h.1,hd.mp h.2⟩]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1,hd.mpr h'.2⟩)]

theorem withinMenu_eq (w : Menu support) (n : ℕ)
    (hr : ∀ j, r j = payoff0 Mixed.tree (m j).val (c j))
    (h : 0 < (sample m c w n).card) :
    withinMenu m c r w n = payoff0 Mixed.tree w.val C := by
  have he : (∑ j ∈ sample m c w n, r j) =
      ∑ _j ∈ sample m c w n, payoff0 Mixed.tree w.val C := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hm,hc⟩ := (Finset.mem_filter.mp hj).2
    rw [hr j, hm, hc]
  have hpos : (0 : ℝ) < (sample m c w n).card := by exact_mod_cast h
  rw [withinMenu, he, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hpos.ne']

theorem estimate_ready (n : ℕ) (hr : ∀ j, r j = payoff0 Mixed.tree (m j).val (c j))
    (h : ready m c n) : estimate κ v m c r n C = 5/8 := by
  rw [estimate, ite_eq_left ⟨rfl,h⟩, withinMenu_eq m c r menuAC n hr h.1,
    withinMenu_eq m c r menuBC n hr h.2]
  change 5/8 * payoff0 Mixed.tree ac C + 3/8 * payoff0 Mixed.tree bc C = (5:ℝ)/8
  norm_num

theorem estimate_bound (n : ℕ) (ha : ∀ j, c j ∈ (m j).val)
    (hr : ∀ j, r j = payoff0 Mixed.tree (m j).val (c j)) :
    ‖estimate κ v m c r n‖ ≤ ‖v‖ + 1 := by
  have hB : 1 ≤ ‖v‖ + 1 := le_add_of_nonneg_left (norm_nonneg _)
  have hy (j : ℕ) : |r j| ≤ ‖v‖ + 1 := by
    refine le_trans ?_ hB
    rw [hr j, Mixed.payoff_at _ (ha j)]
    unfold Mixed.row
    split <;> cases c j <;> norm_num [Mixed.scores]
  refine (pi_norm_le_iff_of_nonneg (by linarith only [hB] : 0 ≤ ‖v‖ + 1)).mpr fun s => ?_
  rw [Real.norm_eq_abs]
  by_cases hs : s = C ∧ ready m c n
  · rw [hs.1, estimate_ready κ v m c r n hr hs.2]
    exact le_trans (by norm_num : |(5:ℝ)/8| ≤ 1) hB
  · rw [estimate, ite_eq_right hs]
    refine harmonic_bound κ v c r n s ?_ hy
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v s).trans (le_add_of_nonneg_right zero_le_one)

end CQL.ScoreBoundaries
