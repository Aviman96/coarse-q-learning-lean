module

public import CQL.TransverseEscape.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A continuous operator along a line segment

December 24, Appendix A, lines 2590–2592.
Average the derivative from the second endpoint to the first. The
fundamental theorem of calculus identifies the resulting operator on
their difference. The integral is continuous even at coincident endpoints.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open MeasureTheory
variable {f : U → Z} {c L : ℝ}

theorem Bound.continuous_derivative (hf : Bound f c L) (hl : 0 ≤ L) :
    Continuous (fderiv ℝ f) :=
  (show LipschitzWith ⟨L, hl⟩ (fderiv ℝ f) from lipschitzWith_iff_norm_sub_le.mpr hf.second).continuous

def meanLinear (f : U → Z) (p : U × U) : U →L[ℝ] Z :=
  ∫ t : ℝ in 0..1, fderiv ℝ f (p.2 + t • (p.1 - p.2))

theorem Bound.continuous_mean (hf : Bound f c L) (hl : 0 ≤ L) :
    Continuous (meanLinear f) := by
  let G := fun (p : U × U) (t : ℝ) => fderiv ℝ f (p.2 + t • (p.1 - p.2))
  have hg : Continuous G.uncurry := by
    refine (hf.continuous_derivative hl).comp ?_
    change Continuous (fun q : (U × U) × ℝ => q.1.2 + q.2 • (q.1.1 - q.1.2))
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1

theorem meanLinear_same [CompleteSpace Z] (f : U → Z) (x : U) :
    meanLinear f (x, x) = fderiv ℝ f x := by
  simp [meanLinear, intervalIntegral.integral_const]

theorem Bound.difference [CompleteSpace Z] (hf : Bound f c L) (hl : 0 ≤ L) (x y : U) :
    meanLinear f (x, y) (x-y) = f x - f y := by
  let γ := fun t : ℝ => y + t • (x-y)
  have hc : Continuous (fun t => fderiv ℝ f (γ t)) :=
    (hf.continuous_derivative hl).comp (by unfold γ; fun_prop)
  have hd (t : ℝ) : HasDerivAt γ (x-y) t := by
    simpa [γ] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
  have he (t : ℝ) : HasDerivAt (f ∘ γ) (fderiv ℝ f (γ t) (x-y)) t :=
    (hf.diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hd t)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => he t)
    ((hc.clm_apply continuous_const).intervalIntegrable _ _)
  rw [meanLinear, ContinuousLinearMap.intervalIntegral_apply
    (hc.intervalIntegrable (μ := volume) 0 1)]
  simpa [γ] using h

end CQL.TransverseEscape
