module

public import CQL.TransverseEscape.Normal
public import CQL.ExpandingVariation.Application

/-!
# Transverse coordinates at an unstable SVE

December 24, Appendix A, lines 2553–2583 and 2585–2604.
Use the sufficient-statistic field in the order `(x, y)`. The expanding
summand is contained in the zero-sum frequency tangent, so restricting
the ambient graph to the physical affine hyperplane imposes a condition
only on the complementary coordinate. The ambient extension is useful
for Taylor estimates on the exit step.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter Avoidance GenericSelection ExpandingVariation
open scoped Topology RealInnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I] {T : ReducedTree I}
    {β : Sensitivity} {v : Valuation I}

/-- The expanding part is tangent, so in the affine state space the allowed
complementary coordinates are independent of the expanding coordinate. -/
theorem affine_chart (T : ReducedTree I) (β : Sensitivity) (v : Valuation I)
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : plus (derivative T β v) ≃L[ℝ] U)
    (q : nonpositive (derivative T β v) ≃L[ℝ] Z)
    (u : U) (z : Z) :
    let p := stationary T β v
    let J := derivative T β v
    total I (p + (coordinatesFor J e q).symm (u, z)) = total I p + total I (q.symm z) := by
  intro p J
  have hh : total I (e.symm u) = 0 :=
    (tangent T) ((inside T β v) (e.symm u).property)
  rw [coordinatesFor_symm, map_add, map_add]
  change total I p + (total I (e.symm u) + total I (q.symm z)) = _
  rw [hh, zero_add]

/-- At every unstable SVE this supplies all the positive coordinates,
the invariant graph, and the expanding estimates used in the stopped recursion. -/
theorem stationary_chart (hv : IsSVE T β v) (he : expanding T β v) :
    let J := derivative T β v
    let p := stationary T β v
    let U := Orthogonal (plus J)
    let Z := Orthogonal (nonpositive J)
    plus J ≠ ⊥ ∧
    ∃ (e : plus J ≃L[ℝ] U) (q : nonpositive J ≃L[ℝ] Z)
      (d M V K r : ℝ) (φ : Z → U) (A : Pair I → U →L[ℝ] U),
      let Y := coordinate p (coordinatesFor J e q) φ
      0 ≤ M ∧ Candidate φ M V ∧ A p = transport e (fast J) ∧
      (∀ u, 2*d*‖u‖^2 ≤ ⟪u, A p u⟫) ∧
      (∀ x, fderiv ℝ Y p x = e (project J x)) ∧ Chart (sufficientDrift T β) p Y A d K r := by
  intro J p U Z
  obtain ⟨d, hd, e, q, hu, hz⟩ := pair_coords J
  refine ⟨nontrivial_expansion hv he, e, q, d, ?_⟩
  have hf : ContDiffAt ℝ 2 (sufficientDrift T β) p := (stationary_smooth T β v).of_le (by simp)
  exact normal_form hf (stationary_zero hv) J rfl hd e q hu hz

end CQL.TransverseEscape
