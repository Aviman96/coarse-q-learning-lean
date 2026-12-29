module

public import CQL.TransverseEscape.Stationary
import Mathlib.Analysis.ODE.Gronwall

/-!
# Restriction and local invariance of the graph

December 24, Appendix A, lines 2554 and 2585–2591. The ambient graph
restricts to the affine constraint with the same expanding variable.
Along any solution staying in the ball, the transverse coordinate solves
a homogeneous linear equation with continuous coefficients. Uniqueness
follows directly by Grönwall's inequality.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Avoidance ExpandingVariation GenericSelection

variable {E U Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- At fixed complementary coordinate, the frequency total does not
depend on the expanding coordinate. On that same fiber the zero set
of the transverse coordinate is exactly the constructed graph. -/
theorem affine_graph {I : Type*} [Fintype I] [DecidableEq I]
    (T : ReducedTree I) (β : Sensitivity) (v : Valuation I)
    (e : plus (derivative T β v) ≃L[ℝ] U)
    (q : nonpositive (derivative T β v) ≃L[ℝ] Z)
    (φ : Z → U) (u : U) (z : Z) :
    let p := stationary T β v
    let L := coordinatesFor (derivative T β v) e q
    let w := p + L.symm (u, z)
    (total I w = 1 ↔ total I (q.symm z) = 0) ∧
      (coordinate p L φ w = 0 ↔ u = φ z) := by
  intro p L w
  have hp : total I p = 1 := sum_propensity T β v
  have hs : shift p L w = (u, z) := by
    rw [shift, show w - p = L.symm (u, z) from add_sub_cancel_left _ _, L.apply_symm_apply]
  constructor
  · rw [show total I w = total I p + total I (q.symm z) from affine_chart T β v e q u z,
      hp, add_eq_left]
  · rw [coordinate, Function.comp_apply, hs, transverse, sub_eq_zero]

/-- A solution starting on the graph stays on it throughout each time
interval on which it stays in the chart. Right derivatives suffice. -/
theorem Chart.flow_invariant {F : E → E} {p : E} {Y : E → U}
    {A : E → U →L[ℝ] U} {d K r a b : ℝ} {w : ℝ → E}
    (h : Chart F p Y A d K r) (hw : ContinuousOn w (Icc a b))
    (hF : ∀ t ∈ Ico a b, HasDerivWithinAt w (F (w t)) (Ici t) t)
    (hr : ∀ t ∈ Ico a b, dist (w t) p < r) (ha : Y (w a) = 0) :
    ∀ t ∈ Icc a b, Y (w t) = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.continuous.comp_continuousOn hw)
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := Y ∘ w) (f' := fun t => A (w t) (Y (w t))) (K := C)
    (h.smooth.diff.continuous.comp_continuousOn hw) ?_ ha ?_
  · intro t ht
    rw [← (h.local_data _ (hr t ht)).2.2.1]
    exact (h.smooth.diff _).hasFDerivAt.comp_hasDerivWithinAt t (hF t ht)
  · intro t ht
    exact ((A (w t)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC t (Ico_subset_Icc_self ht)) (norm_nonneg _))

end CQL.TransverseEscape
