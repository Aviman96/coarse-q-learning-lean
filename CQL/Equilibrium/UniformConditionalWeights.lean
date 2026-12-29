module

public import CQL.Equilibrium.UniformLogit

/-! Appendix B.5, equation (B.9). Factor all available menu weights by the
same exponential before estimating their normalization. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- Probability weights normalized on the complete closest-menu set at the fixed center. -/
def closestMenuWeight (u : Valuation S) (s : S) (ω : Menu T.support) : ℝ :=
  if ω ∈ closestMenus T u s then T.parameters.mass ω / closestMass T u s else 0

theorem sum_on_closestMenus (u : Valuation S) (s : S) (f : Menu T.support → ℝ) :
    ∑ ω ∈ menusFor T.support s, (if ω ∈ closestMenus T u s then f ω else 0) =
      ∑ ω ∈ closestMenus T u s, f ω := by
  rw [← Finset.sum_filter]
  congr 1
  ext ω
  simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => (Finset.mem_filter.mp h).1

variable {T} {u v : Valuation S} {a : Selector T.support} {η : ℝ}

/-- The conditional-weight estimate at every valuation that preserves all strict
center comparisons by a common positive margin. This also applies to an off-path class. -/
theorem IsStrictSelector.conditionalWeight_error (ha : IsStrictSelector T.support u a)
    (hη : 0 < η) (hg : ∀ i j, u i < u j → η ≤ v j - v i)
    (s t : S) (hclosest : ∀ ω ∈ menusFor T.support s, ω ∈ closestMenus T u s ↔ (a ω).val = t)
    (hoff : ∀ ω ∈ menusFor T.support s, (a ω).val ≠ t → u t < u (a ω).val)
    (β : Sensitivity) :
    ∑ ω ∈ menusFor T.support s, |conditionalWeight T β v s ω - closestMenuWeight T u s ω| ≤
      (2 * (Fintype.card S : ℝ)^2 / closestMass T u s) * Real.exp (-((β:ℝ)*η)) := by
  let := T.support.nonempty_class
  let n : ℝ := Fintype.card S
  let E := Real.exp (-((β:ℝ)*η))
  let m := T.parameters.mass
  let P := closestMass T u s
  let K := closestMenus T u s
  let D := menusFor T.support s
  let scale := Real.exp ((β:ℝ)*(v t-v s))
  let f (ω : Menu T.support) := scale * logit β v ω.val s
  let p (ω : Menu T.support) := m ω * f ω
  let q (ω : Menu T.support) := if ω ∈ K then m ω else 0
  let A := ∑ ω ∈ D, p ω
  have hp : 0 < P := closestMass_pos T u s
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := S)
  have he : 0 ≤ E := (Real.exp_pos _).le
  have hscale : 0 < scale := Real.exp_pos _
  have hm (ω : Menu T.support) : 0 ≤ m ω := (T.parameters.mass_pos ω).le
  have hfv (ω : Menu T.support) : 0 ≤ f ω := mul_nonneg hscale.le (logit_nonneg _ _ _ _)
  have hq (ω : Menu T.support) : 0 ≤ q ω := by dsimp [q]; split <;> positivity [hm ω]
  have hsum : ∑ ω ∈ D, q ω = P := sum_on_closestMenus T u s m
  have hf (ω : Menu T.support) (hw : ω ∈ D) : f ω =
      Real.exp ((β:ℝ)*(v t-v (a ω).val)) * logit β v ω.val (a ω).val :=
    scaled_logit_eq β v ω.val (mem_menusFor.mp hw) (a ω).property t
  have hclose (ω : Menu T.support) (hw : ω ∈ D) (hc : ω ∈ K) :
      f ω = logit β v ω.val (a ω).val := by
    rw [hf ω hw, (hclosest ω hw).1 hc]
    simp
  have hstrict : IsStrictSelector T.support v a := fun ω i hi hne =>
    sub_pos.mp (hη.trans_le (hg i _ (ha ω i hi hne)))
  have hwinner (ω : Menu T.support) : 1/n ≤ logit β v ω.val (a ω).val := by
    have h := (logit_loss_envelope T.support β v ⟨ω, a ω⟩).1
    simpa [loss, hstrict.menuMax_eq, n] using h
  have lower : P/n ≤ A := calc
    P/n = ∑ ω ∈ D, q ω / n := by rw [← Finset.sum_div, hsum]
    _ ≤ A := by
      apply Finset.sum_le_sum
      intro ω hw
      by_cases hc : ω ∈ K
      · rw [show q ω = m ω from ite_eq_left hc]
        change m ω / n ≤ m ω * f ω
        rw [hclose ω hw hc, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hwinner ω) (hm ω)
      · rw [show q ω = 0 from ite_eq_right hc, zero_div]
        exact mul_nonneg (hm _) (hfv _)
  have haPos : 0 < A := (div_pos hp hn).trans_le lower
  have error (ω : Menu T.support) (hw : ω ∈ D) : |p ω-q ω| ≤ m ω * (n*E) := by
    by_cases hc : ω ∈ K
    · rw [show q ω = m ω from ite_eq_left hc]
      change |m ω * f ω - m ω| ≤ _
      rw [← mul_sub_one, abs_mul, abs_of_nonneg (hm _), hclose ω hw hc]
      apply mul_le_mul_of_nonneg_left _ (hm _)
      simpa only [ite_true] using ha.logit_winner_error hg β ω (a ω).val
    · have hu := hoff ω hw (fun he => hc ((hclosest ω hw).2 he))
      have hexp : Real.exp ((β:ℝ)*(v t-v (a ω).val)) ≤ E :=
        Real.exp_le_exp.mpr (by have hh := hg t _ hu; nlinarith [mul_nonneg β.coe_nonneg (sub_nonneg.mpr hh)])
      have hsmall : f ω ≤ E := by
        rw [hf ω hw]
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (logit_le_one _ _ _ _)).trans hexp
      rw [show q ω = 0 from ite_eq_right hc, sub_zero, abs_of_nonneg (mul_nonneg (hm _) (hfv _))]
      exact mul_le_mul_of_nonneg_left (hsmall.trans (le_mul_of_one_le_left he hn1)) (hm _)
  have total : ∑ ω ∈ D, |p ω-q ω| ≤ n*E := calc
    _ ≤ ∑ ω ∈ D, m ω * (n*E) := Finset.sum_le_sum error
    _ ≤ 1 * (n*E) := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hn.le he)
      exact (Finset.sum_le_univ_sum_of_nonneg fun ω => hm ω).trans_eq T.parameters.sum_mass
    _ = _ := one_mul _
  have hden : A = scale * propensity T β v s := by
    change ∑ ω ∈ D, m ω * (scale * logit β v ω.val s) =
      scale * ∑ ω ∈ D, m ω * logit β v ω.val s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have compare := sum_abs_normalized_sub_le (A := A) (P := P) D p q (fun ω _ => hq ω) rfl hsum haPos hp
  have eval (ω : Menu T.support) : p ω/A = conditionalWeight T β v s ω := by
    rw [hden]
    unfold p f m conditionalWeight
    field_simp [hscale.ne', (propensity_pos T β v s).ne']
  have evalq (ω : Menu T.support) : q ω/P = closestMenuWeight T u s ω := by
    by_cases hc : ω ∈ closestMenus T u s <;> simp [q, P, m, K, closestMenuWeight, hc]
  simp_rw [eval, evalq] at compare
  refine compare.trans ((mul_le_mul_of_nonneg_left total (div_nonneg (by norm_num) haPos.le)).trans ?_)
  calc
    (2/A)*(n*E) ≤ (2/(P/n))*(n*E) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (div_pos hp hn) lower) (mul_nonneg hn.le he)
    _ = _ := by
      change (2/(P/n))*(n*E) = 2*n^2/P*E
      field_simp [hp.ne', hn.ne']

/-- Equation (B.9), uniformly over every class and ambient valuation in one closed
ball. The same positive separation is available when estimating the derivative. -/
theorem IsStrictSelector.uniform_conditionalWeights (ha : IsStrictSelector T.support u a)
    (hu : HasUniqueClosestWinner T.support u a) :
    ∃ r η C : ℝ, 0 < r ∧ 0 < η ∧ 0 < C ∧ ∀ v ∈ Metric.closedBall u r,
      (∀ i j, u i < u j → η ≤ v j - v i) ∧
      ∀ (β : Sensitivity) (s : S),
        ∑ ω ∈ menusFor T.support s, |conditionalWeight T β v s ω - closestMenuWeight T u s ω| ≤
          C * Real.exp (-((β:ℝ)*η)) := by
  obtain ⟨r, δ, hr, hδ, hgap⟩ := exists_closedBall_strict_gaps T u
  obtain ⟨t, ht⟩ := ha.exists_closestWinner hu
  let c (s : S) := 2 * (Fintype.card S : ℝ)^2 / closestMass T u s
  have hc (s : S) : 0 ≤ c s := by dsimp [c]; positivity [closestMass_pos T u s]
  have hsum : 0 ≤ ∑ s, c s := Finset.sum_nonneg fun i _ => hc i
  refine ⟨r, δ, 1 + ∑ s, c s, hr, hδ, by linarith, fun v hv => ⟨hgap v hv, fun β s => ?_⟩⟩
  refine (ha.conditionalWeight_error hδ (hgap v hv) s (t s) (ht s).2.1 (ht s).2.2 β).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have h := Finset.single_le_sum (s := Finset.univ) (fun i _ => hc i) (Finset.mem_univ s)
  change c s ≤ _
  linarith

end CQL
