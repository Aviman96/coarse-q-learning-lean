module

public import CQL.ShiftGraph.Augment

/-!
# The two determinants in the fold test

The augmented equation has the full residual as its first component
and its state determinant as its last component. Its Jacobian uses
the original state and real sensitivity coordinates.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped NNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (m : PositiveSimplex (Menu H)) (π d : Incidence H → ℝ)

theorem residual_observations (L : Valuation S →L[ℝ] ℝ) :
    Form (fun t x => L (equation (along m π d t) x)) :=
  observe (equation_form m π d) L

theorem state_form_det : Form (fun t x => stateDet (equation (along m π d t)) x) := by
  apply determinant_form (fun t x =>
    (fderiv ℝ (equation (along m π d t)) x).toLinearMap.comp
      (LinearMap.inl ℝ (Valuation S) ℝ))
  intro L v
  exact observed_direction (residual_observations m π d)
    (fun t x => (analytic_equation _ x).differentiableAt) L (v,0)

theorem fold_observations (L : Plane S →L[ℝ] ℝ) :
    Form (fun t x => L (foldMap (equation (along m π d t)) x)) :=
  observe_prod (residual_observations m π d) (state_form_det m π d) L

theorem augmented_form :
    Form (fun t x => foldJacobian (equation (along m π d t)) x) := by
  apply determinant_form (fun t x =>
    (fderiv ℝ (foldMap (equation (along m π d t))) x).toLinearMap)
  intro L v
  exact observed_direction (fold_observations m π d)
    (fun t x => (analyticAt_foldMap (analytic_equation _ x)).differentiableAt) L v

end CQL.ShiftGraph
