module

public import CQL.TransverseEscape.Ambient
public import CQL.TransverseEscape.Chart

/-!
# Transverse coordinates at a smooth equilibrium

December 24, Appendix A, lines 2585–2604.
Combine the invariant graph with the adapted coordinates. The derivative
at the equilibrium and the coefficient there are explicit, so the
variation calculation uses the same spectral projection as the drift.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology RealInnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

open ExpandingVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {p : E} {d : ℝ} [FiniteDimensional ℝ U] [FiniteDimensional ℝ Z]

/-- A graph in the full generalized splitting with global transverse coordinate. -/
theorem normal_form (hf : ContDiffAt ℝ 2 F p) (h0 : F p = 0)
    (J : Module.End ℝ E) (hj : J = (fderiv ℝ F p).toLinearMap) (hd : 0 < d)
    (e : plus J ≃L[ℝ] U) (q : nonpositive J ≃L[ℝ] Z)
    (he : ∀ x, 7*d*‖e x‖^2 ≤ ⟪e x, e (fast J x)⟫)
    (hq : ∀ x, ⟪q x, q (slow J x)⟫ ≤ d*‖q x‖^2) :
    let T := coordinatesFor J e q
    ∃ (M V K r : ℝ) (φ : Z → U) (A : E → U →L[ℝ] U),
      0 ≤ M ∧ Candidate φ M V ∧ A p = transport e (fast J) ∧
      (∀ u, 2*d*‖u‖^2 ≤ ⟪u, A p u⟫) ∧
      (∀ x, fderiv ℝ (coordinate p T φ) p x = e (project J x)) ∧
      Chart F p (coordinate p T φ) A d K r := by
  intro T
  have hb (u : U) : 7*d*‖u‖^2 ≤ ⟪u, transport e (fast J) u⟫ := by
    simpa only [e.apply_symm_apply, transport_apply] using he (e.symm u)
  have hc (z : Z) : ⟪z, transport q (slow J) z⟫ ≤ d*‖z‖^2 := by
    simpa only [q.apply_symm_apply, transport_apply] using hq (q.symm z)
  have hdiag (w : U × Z) : transport T (fderiv ℝ F p).toLinearMap w =
      (transport e (fast J) w.1, transport q (slow J) w.2) := by
    rw [← hj]
    exact diagonalize J e q w
  obtain ⟨M, V, φ, A, hm, hφ, ha, ha₀, h⟩ := ambient_equation hf h0 hd hdiag hb hc
  obtain ⟨K, r, hyr⟩ := chart_exists hd hf.continuousAt h0
    (hφ.coordinate_bound hm) (hφ.coordinate_at hm).1 ha h
    (expand_near hd hb ha.continuousAt ha₀)
  refine ⟨M, V, K, r, φ, A, hm, hφ, ha₀, ?_, (hφ.coordinate_at hm).2, hyr⟩
  intro u
  rw [ha₀]
  linarith only [hb u, mul_nonneg hd.le (sq_nonneg ‖u‖)]

end CQL.TransverseEscape
