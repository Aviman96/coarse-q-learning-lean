module

public import CQL.Saddle.JointFamily
import Mathlib.Tactic.Abel

/-!
# Lifting the zero curve into the physical simplex

The lifted coordinate subtracts the fixed base equilibrium before
projecting. Its frequency increment has sum zero for all parameters.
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

def lift (p : Plane S) : Extended S :=
  (jointTangentProjection (p.1 - v, probabilities T p - propensity T β v), p.2)

theorem lift_center : lift T β v (v,(β:ℝ)) = center β S := by
  simp [lift,probabilities_eq,center]
  exact map_zero (@jointTangentProjection S _)

theorem lift_smooth : ContDiff ℝ ∞ (lift T β v) := by
  have hh : ContDiff ℝ ∞ (fun p : Plane S =>
      (p.1 - v, probabilities T p - propensity T β v)) :=
    (contDiff_fst.sub contDiff_const).prodMk ((probabilities_smooth T).sub contDiff_const)
  exact (jointTangentProjection.contDiff.comp hh).prodMk contDiff_snd

theorem lift_coordinates (p : Plane S) :
    jointTangentInclusion (lift T β v p).1 =
      (p.1 - v, probabilities T p - propensity T β v) := by
  apply project_coords
  rw [mem_frequencyTangent]
  change ∑ i, (probabilities T p i - propensity T β v i) = 0
  rw [Finset.sum_sub_distrib,probabilities_sum,sum_propensity,sub_self]

theorem lift_valuation (p : Plane S) : (lift T β v p).1.1 = p.1 - v :=
  congrArg Prod.fst (lift_coordinates T β v p)

theorem lift_model (p : Plane S) : model v (lift T β v p) = p := by
  exact Prod.ext (show v + (lift T β v p).1.1 = p.1 by
    rw [lift_valuation]; abel) rfl

theorem lift_mass (p : Plane S) : mass T β v (lift T β v p) = probabilities T p := by
  have e : (lift T β v p).1.2.val = probabilities T p - propensity T β v :=
    congrArg Prod.snd (lift_coordinates T β v p)
  rw [mass,e]; abel

theorem lift_zero {p : Plane S} (h : equation T p = 0) :
    physical T β v (lift T β v p) = 0 := by
  simp [physical,raw,normalized,lift_model,lift_mass,h]
  exact map_zero (@jointTangentProjection S _)

theorem chart_lift (p : Plane S) :
    jointTangentChart (v,propensity T β v) (lift T β v p).1 = (p.1,probabilities T p) := by
  rw [jointTangentChart,lift_coordinates]
  exact Prod.ext (by change v + (p.1 - v) = _; abel)
    (by change propensity T β v + (probabilities T p - propensity T β v) = _; abel)

end CQL.Saddle
