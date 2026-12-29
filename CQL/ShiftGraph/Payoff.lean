module

public import CQL.ShiftGraph.Line

/-!
# Formulas for the actual shifted assessment

All sums use the original supported menus. Positivity of the
class propensity holds everywhere on the real state plane.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped NNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (m : PositiveSimplex (Menu H)) (π d : Incidence H → ℝ)

theorem propensity_form (i : S) :
    Form (fun t (x : Plane S) => propensity (along m π d t) 1 (x.2 • x.1) i) := by
  refine Form.sum (menusFor H i)
    (f := fun _ (x : Plane S) ω => m.val ω * logit 1 (x.2 • x.1) ω.val i) ?_
  intro ω hω
  have hi := mem_menusFor.mp hω
  exact (Form.const (m.val ω)).mul (logit_form ω i hi)

theorem reward_form (i : S) :
    Form (fun t (x : Plane S) => rewardMass (along m π d t) 1 (x.2 • x.1) i) := by
  refine Form.sum (menusFor H i)
    (f := fun t (x : Plane S) ω => m.val ω * logit 1 (x.2 • x.1) ω.val i *
      payoff0 (along m π d t) ω.val i) ?_
  intro ω hω
  have hi := mem_menusFor.mp hω
  exact ((Form.const (m.val ω)).mul (logit_form ω i hi)).mul (payoff_form m π d ω i hi)

theorem equation_form (i : S) :
    Form (fun t x => equation (along m π d t) x i) :=
  (state_form i).sub ((reward_form m π d i).div (propensity_form m π d i)
    fun t x => (propensity_pos (along m π d t) 1 (x.2 • x.1) i).ne')

end CQL.ShiftGraph
