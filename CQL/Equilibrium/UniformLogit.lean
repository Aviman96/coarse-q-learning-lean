module

public import CQL.Equilibrium.ClosestWinners
public import CQL.Equilibrium.ClosestConcentration

/-! Ingredients for the uniform estimates of Lemma B.5, Appendix pp. 60–61.
The normalizations below retain the common exponential on rarely chosen classes. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

/-- Normalizing two nonnegative finite measures changes their total variation error
by at most twice the original error divided by the first total mass. -/
theorem sum_abs_normalized_sub_le {I : Type*} (F : Finset I) (p q : I → ℝ)
    (hq : ∀ i ∈ F, 0 ≤ q i) {A P : ℝ} (hA : ∑ i ∈ F, p i = A) (hP : ∑ i ∈ F, q i = P)
    (ha : 0 < A) (hp : 0 < P) :
    ∑ i ∈ F, |p i/A - q i/P| ≤ (2/A) * ∑ i ∈ F, |p i - q i| := by
  let E := ∑ i ∈ F, |p i - q i|
  have hdiff : |P-A| ≤ E := by
    rw [abs_sub_comm, ← hA, ← hP, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have hterm (i : I) (hi : i ∈ F) :
      |p i / A - q i / P| ≤ |p i - q i|/A + (q i/P)*(|P-A|/A) := by
    have he : p i / A - q i / P = (p i-q i)/A + (q i/P)*((P-A)/A) := by
      field_simp [ha.ne', hp.ne']; ring
    rw [he]
    simpa only [abs_div, abs_of_pos ha, abs_mul, abs_of_nonneg (div_nonneg (hq i hi) hp.le),
      abs_of_nonneg (hq i hi), abs_of_pos hp] using
      (abs_add_le ((p i-q i)/A) ((q i/P)*((P-A)/A)))
  calc
    _ ≤ ∑ i ∈ F, (|p i - q i|/A + (q i/P)*(|P-A|/A)) := Finset.sum_le_sum hterm
    _ = E/A + |P-A|/A := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
        hP, div_self hp.ne', one_mul]
    _ ≤ E/A + E/A := add_le_add le_rfl (div_le_div_of_nonneg_right hdiff ha.le)
    _ = _ := by dsimp [E]; ring

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
  {u v : Valuation S} {a : Selector T.support} {η : ℝ}

/-- A uniformly separated strict winner places exponentially small mass on each loser.
The estimate includes absent input coordinates because their probabilities are zero. -/
theorem IsStrictSelector.logit_loser_le (ha : IsStrictSelector T.support u a)
    (hg : ∀ i j, u i < u j → η ≤ v j - v i) (β : Sensitivity) (ω : Menu T.support) (k : S)
    (hk : k ≠ (a ω).val) : logit β v ω.val k ≤ Real.exp (-((β:ℝ)*η)) := by
  by_cases h : k ∈ ω.val
  · refine (logit_le_exp_gap β v k (a ω).property).trans (Real.exp_le_exp.mpr ?_)
    have hgap := hg k _ (ha ω k h hk)
    nlinarith [mul_nonneg β.coe_nonneg (sub_nonneg.mpr hgap)]
  · rw [logit_of_notMem _ _ h]
    exact (Real.exp_pos _).le

/-- Each coordinate differs from the point mass on the row winner by O(exp(-βη)). -/
theorem IsStrictSelector.logit_winner_error (ha : IsStrictSelector T.support u a)
    (hg : ∀ i j, u i < u j → η ≤ v j - v i) (β : Sensitivity) (ω : Menu T.support) (k : S) :
    |logit β v ω.val k - (if k = (a ω).val then 1 else 0)| ≤
      (Fintype.card S : ℝ) * Real.exp (-((β:ℝ)*η)) := by
  let := T.support.nonempty_class
  let win := (a ω).val
  let E := Real.exp (-((β:ℝ)*η))
  have he : 0 ≤ E := (Real.exp_pos _).le
  have hn : (1:ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  change |logit β v ω.val k - (if k = win then 1 else 0)| ≤ _
  by_cases hk : k = win
  · subst k
    simp only [ite_true, abs_of_nonpos (sub_nonpos.mpr (logit_le_one β v ω.val win))]
    have full := sum_logit_univ β v (T.support.menu_ne _ ω.property)
    have hs := Finset.sum_erase_add (s := Finset.univ) (logit β v ω.val) (Finset.mem_univ win)
    have little : ∑ j ∈ Finset.univ.erase win, logit β v ω.val j ≤ (Fintype.card S : ℝ)*E := calc
      _ ≤ ∑ _ ∈ Finset.univ.erase win, E := Finset.sum_le_sum fun j hj =>
        ha.logit_loser_le hg β ω j (Finset.mem_erase.mp hj).1
      _ ≤ ∑ _ : S, E := Finset.sum_le_univ_sum_of_nonneg fun _ => he
      _ = _ := by simp
    linarith
  · simp only [ite_eq_right hk, sub_zero, abs_of_nonneg (logit_nonneg β v ω.val k)]
    exact (ha.logit_loser_le hg β ω k hk).trans (le_mul_of_one_le_left he hn)

omit [Fintype S] in
/-- Factoring the focal class's numerator by a common reference score gives
the following ratio to the winner's logit on each available row. -/
theorem scaled_logit_eq (β : Sensitivity) (v : Valuation S) (ω : Finset S)
    {s b : S} (hs : s ∈ ω) (hb : b ∈ ω) (t : S) :
    Real.exp ((β:ℝ)*(v t - v s)) * logit β v ω s =
      Real.exp ((β:ℝ)*(v t - v b)) * logit β v ω b := by
  rw [logit_of_mem _ _ hs, logit_of_mem _ _ hb, ← mul_div_assoc, ← mul_div_assoc,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end CQL
