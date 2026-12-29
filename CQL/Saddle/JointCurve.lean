module

public import CQL.Saddle.JointDerivative
public import CQL.Saddle.Lift

/-!
# The tangent and curvature of the physical zero curve
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity
open scoped ContDiff
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
variable {T β v} {g : Plane S → Plane S} {x : ℝ → Plane S}

theorem smooth_curve (c : IsCramerChart (equation T) (v,(β:ℝ)) g x) :
    ContDiffAt ℝ ∞ (lift T β v ∘ x) 0 :=
  (lift_smooth T β v).contDiffAt.comp _ c.analytic.contDiffAt

theorem velocity_lift (c : IsCramerChart (equation T) (v,(β:ℝ)) g x) :
    let y := lift T β v ∘ x
    ((deriv y 0).1.1,(deriv y 0).2) = deriv x 0 := by
  let y := lift T β v ∘ x
  have he : model v ∘ y = x := funext fun _ => lift_model _ _ _ _
  have hu := ((model_smooth v).differentiable (by simp) (y 0)).hasFDerivAt
  have hd : HasDerivAt (model v ∘ y) (fderiv ℝ (model v) (y 0) (deriv y 0)) 0 :=
    hu.comp_hasDerivAt 0 ((smooth_curve c).differentiableAt (by simp)).hasDerivAt
  rw [model_deriv,he] at hd
  exact hd.deriv.symm

theorem acceleration_lift (c : IsCramerChart (equation T) (v,(β:ℝ)) g x) :
    let y := lift T β v ∘ x
    (deriv (deriv y) 0).2 = 1 / foldJacobian (equation T) (v,(β:ℝ)) := by
  dsimp only
  rw [← height_accel (smooth_curve c)]
  exact c.second.deriv

theorem physical_tests (c : IsCramerChart (equation T) (v,(β:ℝ)) g x)
    (hv : IsSVE T β v) :
    let y := lift T β v ∘ x
    let L := liftedRow (-inverseRow g)
    Tests (physical T β v) (center β S) (deriv y 0).1 L ∧
    L (quadratic (physical T β v) (center β S) (deriv y 0).1) =
      -(1 / foldJacobian (equation T) (v,(β:ℝ))) := by
  let y := lift T β v ∘ x
  have hp : y 0 = center β S := by rw [show y 0 = lift T β v (x 0) from rfl,c.at_zero,lift_center]
  have hz : ∀ᶠ t in 𝓝 0, physical T β v (y t) = 0 :=
    c.equations.mono fun _ he => lift_zero _ _ _ he.1
  have ha : deriv y 0 = ((deriv y 0).1,0) := by
    refine Prod.ext rfl ?_
    exact (congrArg Prod.snd (velocity_lift c)).trans (congrArg Prod.snd (chart_velocity c).1)
  have hn : (deriv y 0).1 ≠ 0 := by
    intro he
    exact (chart_velocity c).2 ((congrArg Prod.fst (velocity_lift c)).symm.trans
      (congrArg Prod.fst he))
  have hc : (deriv (deriv y) 0).2 ≠ 0 := by
    rw [acceleration_lift c,← c.iterated]
    exact c.nondegenerate
  have hu := curve_tests (physical_smooth T β v) (smooth_curve c) hp hz ha hn hc
    (physical_left c hv)
  exact ⟨hu.1,hu.2.trans (congrArg Neg.neg (acceleration_lift c))⟩

end CQL.Saddle
