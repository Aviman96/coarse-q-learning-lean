module

public import CQL.Folds.CramerAnalytic

/-!
# Analyticity of the fold test with auxiliary parameters

The differentiated variable is the second coordinate. The ambient
derivative in a direction (0, v) agrees with the derivative on that
slice on a neighborhood of each analytic point. The determinant
expansion follows the one in CramerAnalytic with a variable input.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Filter Function Module
open scoped Topology
variable {W E F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem analytic_slice [CompleteSpace F] {H : W × E → F} {p : W × E}
    (hH : AnalyticAt ℝ H p) (v : E) :
    AnalyticAt ℝ (fun x : W × E => fderiv ℝ (fun y => H (x.1,y)) x.2 v) p := by
  have ha := ((ContinuousLinearMap.apply ℝ F ((0:W),v)).analyticAt _).comp hH.fderiv
  apply ha.congr
  filter_upwards [hH.eventually_analyticAt] with x hx
  have hx' : HasFDerivAt H (fderiv ℝ H x) (x.1,x.2) := hx.differentiableAt.hasFDerivAt
  have hh := hx'.comp (f := fun y : E => (x.1,y)) x.2
    (hasFDerivAt_prodMk_right x.1 x.2)
  exact congrArg (fun L : E →L[ℝ] F => L v) hh.fderiv.symm

variable [FiniteDimensional ℝ E]

theorem analytic_determinant (A : W → E →ₗ[ℝ] E) {p : W}
    (hA : ∀ v, AnalyticAt ℝ (fun x => A x v) p) :
    AnalyticAt ℝ (fun x => LinearMap.det (A x)) p := by
  let b := finBasis ℝ E
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  simp_rw [LinearMap.toMatrix_apply]
  exact ((b.coord (σ i)).toContinuousLinearMap.analyticAt _).comp (hA (b i))

variable {H : W × E × ℝ → E} {p : W × E × ℝ}

theorem state_parameters (hH : AnalyticAt ℝ H p) :
    AnalyticAt ℝ (fun x : W × E × ℝ => stateDet (fun y => H (x.1,y)) x.2) p := by
  apply analytic_determinant (fun x : W × E × ℝ =>
    (fderiv ℝ (fun y => H (x.1,y)) x.2).toLinearMap.comp (LinearMap.inl ℝ E ℝ))
  exact fun v => analytic_slice hH (v,0)

theorem fold_parameters (hH : AnalyticAt ℝ H p) :
    AnalyticAt ℝ (fun x : W × E × ℝ => foldJacobian (fun y => H (x.1,y)) x.2) p := by
  have ha : AnalyticAt ℝ (fun x : W × E × ℝ => foldMap (fun y => H (x.1,y)) x.2) p :=
    hH.prod (state_parameters hH)
  apply analytic_determinant (fun x : W × E × ℝ =>
    (fderiv ℝ (foldMap (fun y => H (x.1,y))) x.2).toLinearMap)
  exact fun v => analytic_slice ha v

end CQL.Folds
