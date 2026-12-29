module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The bounded primitive on the unit interval

A path is extended constantly outside the interval before integration.
The resulting primitive has an ordinary derivative, even at the endpoints.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Constant extension at the two ends of the interval. -/
def extendPath (v : C(I, E)) (s : ℝ) : E := v (projIcc 0 1 zero_le_one s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem continuous_extendPath (v : C(I, E)) : Continuous (extendPath v) :=
  v.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem extendPath_coe (v : C(I, E)) (s : I) : extendPath v s = v s := by
  simp only [extendPath, projIcc_val]

theorem hasDerivAt_primitive (v : C(I, E)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ a in (0 : ℝ)..r, extendPath v a) (extendPath v s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_extendPath v).intervalIntegrable _ _)
    (continuous_extendPath v).aestronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_extendPath v).continuousAt

def primitiveLinear : C(I, E) →ₗ[ℝ] C(I, E) where
  toFun v := ⟨fun s => ∫ a in (0 : ℝ)..(s : ℝ), extendPath v a,
    (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_primitive v s).continuousAt).comp
      continuous_subtype_val⟩
  map_add' v w := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_add ((continuous_extendPath v).intervalIntegrable 0 s)
      ((continuous_extendPath w).intervalIntegrable 0 s)
  map_smul' c v := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_smul c (extendPath v)

/-- Integration starting at zero as a bounded operator on paths. -/
def primitive : C(I, E) →L[ℝ] C(I, E) :=
  primitiveLinear.mkContinuous 1 fun v => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro s
    change ‖∫ a in (0 : ℝ)..(s : ℝ), extendPath v a‖ ≤ ‖v‖
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖v‖) (fun _ _ => v.norm_coe_le_norm _)).trans ?_
    rw [sub_zero, abs_of_nonneg s.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) s.property.2

theorem primitive_apply (v : C(I, E)) (s : I) :
    primitive v s = ∫ a in (0 : ℝ)..(s : ℝ), extendPath v a := rfl

end CQL.AnalyticFlow
