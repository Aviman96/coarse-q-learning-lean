module

public import CQL.Saddle.JointCurve

/-!
# The two saddle-node tests with the actual lifted vectors

The left functional ignores the frequency increment. The right
vector is the valuation nullvector paired with its induced change
in menu-choice propensities. Both scalar quadratic tests are the
negative of the same height acceleration.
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

theorem right_lift (c : IsCramerChart (equation T) (v,(β:ℝ)) g x)
    (hv : IsSVE T β v) :
    let a := (deriv x 0).1
    (deriv (lift T β v ∘ x) 0).1 = (a, propensityTangentDerivative T β v a) := by
  let y := lift T β v ∘ x
  have he : (deriv y 0).1.1 = (deriv x 0).1 := congrArg Prod.fst (velocity_lift c)
  have hh : horizontal (physical T β v) (center β S) (deriv y 0).1 = 0 :=
    (physical_tests c hv).1.right
  rw [physical_horizontal T β v hv] at hh
  have hz : propensityTangentDerivative T β v (deriv y 0).1.1 + (-(deriv y 0).1.2) = 0 :=
    congrArg Prod.snd hh
  rw [he,← sub_eq_add_neg,sub_eq_zero] at hz
  exact Prod.ext he hz.symm

theorem common_tests (c : IsCramerChart (equation T) (v,(β:ℝ)) g x) (hv : IsSVE T β v) :
    let a := (deriv x 0).1
    let L := -inverseRow g
    let A : Tangent S := (a, propensityTangentDerivative T β v a)
    let w := -(1 / foldJacobian (equation T) (v,(β:ℝ)))
    Tests (normalized T) (v,(β:ℝ)) a L ∧
    Tests (physical T β v) (center β S) A (liftedRow L) ∧
    L (quadratic (normalized T) (v,(β:ℝ)) a) = w ∧
    liftedRow L (quadratic (physical T β v) (center β S) A) = w := by
  obtain ⟨hn,en⟩ := normalized_tests c
  have hh := physical_tests c hv
  dsimp only at hh
  rw [right_lift c hv] at hh
  exact ⟨hn,hh.1,en,hh.2⟩

theorem SpectralGraph.physical_node (h : SpectralGraph T)
    (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) :
    SaddleNode (physical T β v) (center β S) := by
  obtain ⟨⟨g,x,c⟩,_⟩ := h.graph.1.fold _ _ hv hs
  refine ⟨physical_smooth _ _ _,physical_zero _ _ _ hv,?_,(deriv (lift T β v ∘ x) 0).1,
    liftedRow (-inverseRow g),(physical_tests c hv).1⟩
  rw [physical_horizontal T β v hv]
  exact h.joint hv hs

end CQL.Saddle
