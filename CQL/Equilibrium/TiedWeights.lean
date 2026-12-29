module

public import CQL.Equilibrium.UniformConditionalWeights

/-! December 24, Appendix B.5, (B.11)–(B.13), physical pp. 68–69.
At the center every closest winner has the same score. For a winning class
the label itself is also common to all its closest menus. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Normalize a common rescaling of the focal choice probabilities across incident
menus. Put the ideal masses first in the comparison so the denominator of the bound
is the mass of the full closest set, even if the focal propensity is very small. -/
theorem conditionalWeight_error_of_scale (T : ReducedTree S) (β : Sensitivity)
    (v u : Valuation S) (s : S) {scale d : ℝ} (hscale : 0 < scale) (hd : 0 ≤ d)
    (hcomp : ∀ ω ∈ menusFor T.support s,
      |scale * logit β v ω.val s - (if ω ∈ closestMenus T u s then 1 else 0)| ≤ d) :
    (∑ ω ∈ menusFor T.support s,
      |conditionalWeight T β v s ω - closestMenuWeight T u s ω|) ≤ 2 / closestMass T u s * d := by
  let D := menusFor T.support s
  let m := T.parameters.mass
  let p (ω : Menu T.support) := m ω * (if ω ∈ closestMenus T u s then (1 : ℝ) else 0)
  let q (ω : Menu T.support) := m ω * (scale * logit β v ω.val s)
  let P := closestMass T u s
  let Q := scale * propensity T β v s
  have hm (ω : Menu T.support) : 0 ≤ m ω := (T.parameters.mass_pos ω).le
  have hp : 0 < P := closestMass_pos T u s
  have hq : 0 < Q := mul_pos hscale (propensity_pos T β v s)
  have hsum : ∑ ω ∈ D, p ω = P := by
    simp only [p, mul_ite, mul_one, mul_zero]
    exact sum_on_closestMenus T u s m
  have hden : ∑ ω ∈ D, q ω = Q := by
    change ∑ ω ∈ D, m ω * (scale * logit β v ω.val s) =
      scale * ∑ ω ∈ D, m ω * logit β v ω.val s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have bound := sum_abs_normalized_sub_le D p q
    (fun ω _ => mul_nonneg (hm ω) (mul_nonneg hscale.le (logit_nonneg _ _ _ _)))
    hsum hden hp hq
  have ep (ω : Menu T.support) : p ω / P = closestMenuWeight T u s ω := by
    by_cases hw : ω ∈ closestMenus T u s <;> simp [p, P, m, closestMenuWeight, hw]
  have eq (ω : Menu T.support) : q ω / Q = conditionalWeight T β v s ω := by
    unfold q Q m conditionalWeight
    field_simp [hscale.ne', (propensity_pos T β v s).ne']
  have err : ∑ ω ∈ D, |p ω - q ω| ≤ d := calc
    _ ≤ ∑ ω ∈ D, m ω * d := by
      apply Finset.sum_le_sum
      intro ω hω
      unfold p q
      rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg (hm ω)]
      exact mul_le_mul_of_nonneg_left (hcomp ω hω) (hm ω)
    _ ≤ 1 * d := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((Finset.sum_le_univ_sum_of_nonneg hm).trans_eq T.parameters.sum_mass) hd
    _ = _ := one_mul _
  calc
    _ = ∑ ω ∈ D, |p ω / P - q ω / Q| := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [ep, eq, abs_sub_comm]
    _ ≤ _ := bound.trans (mul_le_mul_of_nonneg_left err (div_nonneg (by norm_num) hp.le))

variable {T : ReducedTree S} {u v : Valuation S} {a : Selector T.support} {η : ℝ}

/-- At the center, one minimizing score cancels the leading exponential on every
minimizing menu, regardless of which label realizes its maximum. -/
theorem IsStrictSelector.conditionalWeight_error_at_center
    (ha : IsStrictSelector T.support u a) (hg : ∀ i j, u i < u j → η ≤ u j - u i)
    (β : Sensitivity) (s : S) :
    (∑ ω ∈ menusFor T.support s,
      |conditionalWeight T β u s ω - closestMenuWeight T u s ω|) ≤
        (2 * (Fintype.card S : ℝ) / closestMass T u s) * Real.exp (-((β : ℝ) * η)) := by
  let := T.support.nonempty_class
  let n : ℝ := Fintype.card S
  let E := Real.exp (-((β : ℝ) * η))
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := S)
  have hE : 0 < E := Real.exp_pos _
  obtain ⟨ν, hν⟩ := closestMenus_nonempty T u s
  obtain ⟨hs, hmin⟩ := (ha.mem_closestMenus_iff s ν).mp hν
  let t := (a ν).val
  let scale := Real.exp ((β : ℝ) * (u t - u s))
  have hcomp (ω : Menu T.support) (hw : ω ∈ menusFor T.support s) :
      |scale * logit β u ω.val s - (if ω ∈ closestMenus T u s then 1 else 0)| ≤ n * E := by
    have hw' := mem_menusFor.mp hw
    have hle : u t ≤ u (a ω).val := hmin ω hw'
    change |Real.exp _ * _ - _| ≤ _
    rw [scaled_logit_eq β u ω.val hw' (a ω).property t]
    by_cases hc : ω ∈ closestMenus T u s
    · have heq : u t = u (a ω).val := le_antisymm hle
        (((ha.mem_closestMenus_iff s ω).mp hc).2 ν hs)
      rw [ite_eq_left hc, heq, sub_self, mul_zero, Real.exp_zero, one_mul]
      simpa only [ite_true] using ha.logit_winner_error hg β ω (a ω).val
    · have hlt : u t < u (a ω).val := lt_of_le_of_ne hle fun heq =>
        hc ((ha.mem_closestMenus_iff s ω).mpr
          ⟨hw', fun μ hμ => heq ▸ (show u t ≤ u (a μ).val from hmin μ hμ)⟩)
      have hexp : Real.exp ((β : ℝ) * (u t - u (a ω).val)) ≤ E := by
        apply Real.exp_le_exp.mpr
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith [hg t _ hlt]) β.coe_nonneg
      rw [ite_eq_right hc, sub_zero, abs_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (logit_nonneg _ _ _ _))]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (logit_le_one _ _ _ _)).trans
        (hexp.trans (le_mul_of_one_le_left hE.le hn))
  refine (conditionalWeight_error_of_scale T β u u s (Real.exp_pos _)
    (mul_nonneg (zero_le_one.trans hn) hE.le) hcomp).trans_eq ?_
  dsimp [n, E]
  ring

end CQL
