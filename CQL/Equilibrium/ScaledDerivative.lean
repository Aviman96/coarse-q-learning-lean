module

public import CQL.Equilibrium.ScaledLimits
public import CQL.Dynamics.LocalCorrespondence

/-!
# Derivative in inverse sensitivity coordinates

When differentiating, keep the translation fixed at its base value.
Then all directions are scaled by the same positive factor.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled
open Regularity.Continuation
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

theorem scaled_assessment (T : ReducedTree S) (c : Valuation S) (a : S) (y : Valuation S)
    {β : Sensitivity} (hβ : 0 < (β : ℝ)) :
    assessment T β (intercept a c + (β : ℝ)⁻¹ • y) = assessment T 1 y := by
  have he : intercept a c + (β : ℝ)⁻¹ • y =
      fun s => value a (β : ℝ)⁻¹ y s + (c a - y a) := by
    funext s
    change c a + (β : ℝ)⁻¹ * y s = y a + (β : ℝ)⁻¹ * y s + (c a - y a)
    ring
  rw [he,assessment_add_const]
  funext s
  unfold assessment rewardMass propensity
  rw [profile a y hβ]

theorem scaled_derivative (T : ReducedTree S) (a : S) (y : Valuation S)
    {β : Sensitivity} (hβ : 0 < (β : ℝ)) :
    fderiv ℝ (assessment T β) (value a (β : ℝ)⁻¹ y) =
      (β : ℝ) • fderiv ℝ (assessment T 1) y := by
  let k := (β : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Valuation S)
  have hk : HasFDerivAt (fun z => intercept a y + (β : ℝ)⁻¹ • z) k y :=
    k.hasFDerivAt.const_add (intercept a y)
  have ha := ((hasFDerivAt_assessment T β (value a (β : ℝ)⁻¹ y)).differentiableAt.hasFDerivAt).comp
    (f := fun z => intercept a y + (β : ℝ)⁻¹ • z) y hk
  simp only [Function.comp_def,scaled_assessment T y a _ hβ] at ha
  have he := ha.fderiv
  ext d s
  rw [he]
  simp [k, hβ.ne']

theorem continuous_unit_derivative :
    Continuous (fun z : Parameters H × Valuation S =>
      fderiv ℝ (assessment (plant z.1) 1) z.2) := by
  have he (z : Parameters H × Valuation S) :
      fderiv ℝ (assessment (plant z.1) 1) z.2 =
        fderiv ℝ (normalizedDrift (plant z.1) 1) z.2 + ContinuousLinearMap.id ℝ _ := by
    rw [(hasFDerivAt_normalizedDrift _ _ _).fderiv,(hasFDerivAt_assessment _ _ _).fderiv]
    exact (sub_add_cancel _ _).symm
  simp_rw [he]
  exact (continuous_derivative.comp ((continuous_fst.prodMk continuous_const).prodMk
    continuous_snd : Continuous (fun z : Parameters H × Valuation S => ((z.1,(1:Sensitivity)),z.2)))).add
    continuous_const

end CQL.Scaled
