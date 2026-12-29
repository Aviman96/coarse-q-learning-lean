module

public import CQL.Equilibrium.HighSingleton
import Mathlib.Tactic.Ring

/-!
# December D.11, diagonal estimate

The derivative is written with the full supported menu sum. Unavailable
classes have probability zero, and singleton probabilities are one.
-/

@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (i : S)

theorem assessment_diagonal_formula :
    fderiv ℝ (assessment T β) v (Pi.single i 1) i =
      (β : ℝ) / propensity T β v i * ∑ ω : Menu T.support,
        T.parameters.mass ω * (logit β v ω.val i * (1 - logit β v ω.val i)) *
          (payoff0 T ω.val i - assessment T β v i) := by
  let f := fun ω : Menu T.support =>
    T.parameters.mass ω * (logit β v ω.val i * (1 - logit β v ω.val i)) *
      (payoff0 T ω.val i - assessment T β v i)
  have he : ∑ ω ∈ menusFor T.support i, f ω = ∑ ω, f ω := by
    refine sum_subset (subset_univ _) ?_
    intro ω _ hω
    simp [f, mt mem_menusFor.mpr hω]
  rw [(hasFDerivAt_assessment T β v).fderiv, assessmentDerivative_apply_logit, ← he, mul_sum]
  refine sum_congr rfl ?_
  intro ω _
  rw [← (hasFDerivAt_logit β v ω.val i).fderiv, logit_partial, ite_eq_left rfl]
  dsimp only [f]
  ring

/-- Only competitive incidences require a lower bound on payoff surplus. -/
theorem assessment_diagonal_lower {d : ℝ} (hd : 0 ≤ d)
    (gap : ∀ ω ∈ competitive T i, d ≤ payoff0 T ω.val i - assessment T β v i) :
    (β : ℝ) * d * (∑ ω : Menu T.support,
        T.parameters.mass ω * (logit β v ω.val i * (1 - logit β v ω.val i))) ≤
      fderiv ℝ (assessment T β) v (Pi.single i 1) i := by
  let f := fun ω : Menu T.support =>
    T.parameters.mass ω * (logit β v ω.val i * (1 - logit β v ω.val i))
  have hf (ω : Menu T.support) : 0 ≤ f ω :=
    mul_nonneg (T.parameters.mass_pos ω).le
      (mul_nonneg (logit_nonneg _ _ _ _) (sub_nonneg.mpr (logit_le_one _ _ _ _)))
  have hb : (β : ℝ) ≤ (β : ℝ) / propensity T β v i := by
    exact (le_div_iff₀ (propensity_pos T β v i)).mpr
      (mul_le_of_le_one_right β.coe_nonneg (propensity_le_one T β v i))
  rw [assessment_diagonal_formula]
  calc
    _ = (β : ℝ) * ∑ ω, f ω * d := by rw [← sum_mul, mul_assoc, mul_comm d]
    _ ≤ _ := by
      refine mul_le_mul hb (sum_le_sum ?_) (sum_nonneg fun ω _ => mul_nonneg (hf ω) hd)
        (β.coe_nonneg.trans hb)
      intro ω _
      by_cases hi : i ∈ ω.val
      · by_cases hs : ω.val = {i}
        · simp [f, hs]
        exact mul_le_mul_of_nonneg_left (gap ω (competitive_of_ne_singleton T hi hs)) (hf ω)
      · simp [f, hi]

end CQL.HighSingleton
