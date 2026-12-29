module

public import CQL.MenuScores.Plans
public import CQL.MenuScores.State
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A direct ranking policy with vanishing exploration frequency

This is an additional implementation of direct evaluation in §5.2. It
explores a ranking with fewer than √k visits if any such ranking exists,
and otherwise uses any highest estimated ranking. The cell experiment
and fixed-sensitivity comparison do not use this exploration rule.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.MenuScores
open Probability

variable {I : Type*} [DecidableEq I]

/-- A rule on the count and valuation state. It allows arbitrary resolution
of both kinds of ties. -/
def ExploreOrMaximize (k : ℕ) (m : Memory I) (i : I) : Prop :=
  (m.2 i : ℝ) < Real.sqrt k ∨
    ((∀ j, Real.sqrt k ≤ (m.2 j : ℝ)) ∧ ∀ j, m.1 j ≤ m.1 i)

def share (z : ℕ → I) (i : I) (k : ℕ) : ℝ := visitsBefore z k i / (k : ℝ)

private theorem rare (z : ℕ → I) (i : I)
    (h : ∀ᶠ k in atTop, z k = i → (visitsBefore z k i : ℝ) < Real.sqrt k) :
    Tendsto (share z i) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let c : ℝ := visitsBefore z N i + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have bound (n : ℕ) (hn : N ≤ n) : (visitsBefore z n i : ℝ) ≤ c + Real.sqrt n := by
    induction n, hn using Nat.le_induction with
    | base => exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    | succ n hn ih =>
      have hm := Real.sqrt_le_sqrt (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ n))
      rw [visitsBefore_succ]
      by_cases hi : z n = i
      · rw [visitIndicator,ite_eq_left hi,add_comm]
        exact add_le_add hc ((hN n hn hi).le.trans hm)
      · rw [visitIndicator,ite_eq_right hi,add_zero]
        exact ih.trans (add_le_add_right hm _)
  have hs : Tendsto (fun n : ℕ => Real.sqrt n / n) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    change (Real.sqrt n)⁻¹ = Real.sqrt n / n
    field_simp [Real.sqrt_pos.mpr hp]
    exact (Real.sq_sqrt hp.le).symm
  have ht := (tendsto_const_div_atTop_nhds_zero_nat c).add hs
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← add_div]
  exact div_le_div_of_nonneg_right (bound n hn) (Nat.cast_nonneg _)

variable [Fintype I] {κ : Prior I} {v₀ : Valuation I} {z : ℕ → I} {r : ℕ → ℝ}

theorem share_total (z : ℕ → I) {n : ℕ} (hn : 0 < n) :
    ∑ i, share z i n = 1 := by
  simp only [share,← Finset.sum_div,← Nat.cast_sum,sum_visitsBefore]
  exact div_self (Nat.cast_ne_zero.mpr hn.ne')

theorem persistent (h : ∀ k, ExploreOrMaximize k (memory κ v₀ z r k) (z k)) (i : I) :
    Tendsto (fun n => visitsBefore z n i) atTop atTop := by
  have hm : Monotone (fun n => visitsBefore z n i) := by
    simp only [visitsBefore_eq_count]
    exact Nat.count_monotone _
  apply hm.tendsto_atTop_atTop
  intro b
  by_contra hb
  push Not at hb
  have hl := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    (b : ℝ)
  have hz (j : I) (_ : j ∈ Finset.univ) : Tendsto (share z j) atTop (𝓝 0) := by
    apply rare
    filter_upwards [hl] with k hk he
    subst j
    rcases h k with h1|h2
    · exact h1
    · exact False.elim ((Nat.cast_lt (α := ℝ) |>.mpr (hb k)).not_ge (hk.trans (h2.1 i)))
  have ht := tendsto_finsetSum _ hz
  simp only [Finset.sum_const_zero] at ht
  have h1 : Tendsto (fun n => ∑ j, share z j n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ hn => (share_total z hn).symm)
  exact zero_ne_one (tendsto_nhds_unique ht h1)

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem greedy_average {κ : Prior (ClassRanking S)} {v₀ : Valuation (ClassRanking S)}
    {z : ℕ → ClassRanking S} {r : ℕ → ℝ}
    (h : ∀ k, ExploreOrMaximize k (memory κ v₀ z r k) (z k))
    (hv : Tendsto (learningValuation κ v₀ z r) atTop (𝓝 (rankingWelfare T))) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, rankingWelfare T (z k)) / n)
      atTop (𝓝 (coarseWelfare T)) := by
  let gap (a : ClassRanking S) := rankingWelfare T a - coarseWelfare T
  have hl (a : ClassRanking S) (_ : a ∈ Finset.univ) :
      Tendsto (fun k => share z a k * gap a) atTop (𝓝 0) := by
    by_cases he : rankingWelfare T a = coarseWelfare T
    · simp [gap,he]
    have hz : Tendsto (share z a) atTop (𝓝 0) := by
      apply rare
      filter_upwards [eventual_best T hv] with k hk ha
      subst a
      exact (h k).resolve_right (fun g => he (hk _ g.2))
    simpa only [zero_mul] using hz.mul_const (gap a)
  have ht := (tendsto_finsetSum _ hl).add_const (coarseWelfare T)
  simp only [Finset.sum_const_zero,zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have e : (∑ a, share z a n * gap a) = (∑ k ∈ Finset.range n, gap (z k)) / n := by
    simp only [share,visitsBefore_eq_sum_indicator,div_mul_eq_mul_div,← Finset.sum_div,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [visitIndicator,ite_mul]
  rw [e]
  simp only [gap,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,sub_div]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'),sub_add_cancel]

end CQL.MenuScores
