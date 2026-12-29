module

public import CQL.TransverseEscape.Euler
public import CQL.TransverseEscape.CompactGraph

/-!
# From Euler steps to tangency of the vector field

December 24, Appendix A, lines 2585–2591.
The defect is the expanding component of the vector field minus the
derivative of the graph applied to the other component. The error in the
Euler graph equation and the Taylor error are both quadratic in the step.
After division by the step the defect tends to zero at each fixed point.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology RealInnerProductSpace

variable {U Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable {f : U × Z → U} {g : U × Z → Z} {R B : U →L[ℝ] U} {C : Z →L[ℝ] Z}
    {d L K M V h : ℝ} {φ : Z → U}

def along (C : Z →L[ℝ] Z) (g : U × Z → Z) (φ : Z → U) (z : Z) :=
  C z + g (graphMap φ z)

def defect (B : U →L[ℝ] U) (C : Z →L[ℝ] Z) (f : U × Z → U) (g : U × Z → Z)
    (φ : Z → U) (z : Z) :=
  B (φ z) + f (graphMap φ z) - fderiv ℝ φ z (along C g φ z)

theorem euler_approximation (hc : Candidate φ M V) (hm : 0 ≤ M) (hh : 0 < h)
    (hi : ∀ x, euler h B (R x) = x)
    (he : ∀ z, ‖φ z - transform f g R (euler h C) h φ z‖ ≤ h^2) (z : Z) :
    ‖defect B C f g φ z‖ ≤ h * (1+h*‖B‖ + M * ‖along C g φ z‖^2) := by
  let v := along C g φ z
  let y := z + h • v
  let x := φ z - transform f g R (euler h C) h φ z
  have hs : stepMap g (euler h C) h φ z = y := by
    change z + h • C z + h • g (graphMap φ z) = z + h • (C z + g (graphMap φ z))
    rw [add_assoc, smul_add]
  -- Multiplying the approximate graph equation by the forward Euler
  -- step eliminates R. The only other term is the Taylor remainder at z.
  have hx : h • defect B C f g φ z =
      euler h B x + (φ y - φ z - fderiv ℝ φ z (h • v)) := by
    unfold x transform
    rw [hs, map_sub, hi, euler_apply, defect, smul_sub, smul_add, map_smul]
    unfold v
    abel
  have hb : ‖euler h B x‖ ≤ (1+h*‖B‖)*h^2 := by
    have hu : ‖euler h B‖ ≤ 1+h*‖B‖ := by
      unfold euler
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      exact add_le_add ContinuousLinearMap.norm_id_le le_rfl
    exact ((euler h B).le_opNorm x).trans
      (mul_le_mul hu (he z) (norm_nonneg _) (by positivity))
  have ht := hc.bounds.taylor hm z y
  have hsub : y-z = h • v := add_sub_cancel_left _ _
  rw [hsub, norm_smul, Real.norm_of_nonneg hh.le] at ht
  apply le_of_mul_le_mul_left _ hh
  rw [← Real.norm_of_nonneg hh.le, ← norm_smul, hx]
  apply (norm_add_le _ _).trans
  refine (add_le_add hb ht).trans_eq ?_
  unfold v
  rw [Real.norm_of_nonneg hh.le]
  ring

theorem small_step [FiniteDimensional ℝ U] (hf : Small f g d L K)
    (hm : 0 ≤ M) (hl : 2*L ≤ d*M) (hv : K ≤ 7*d*V) (hv' : 0 ≤ V)
    (hb : ∀ x, 7*d*‖x‖^2 ≤ ⟪x, B x⟫)
    (hc : ∀ x, ⟪x, C x⟫ ≤ d*‖x‖^2) (hh : 0 < h)
    (hu : h*(2*d+d/4)^2 ≤ d) (hs : h*‖C‖^2 ≤ d) :
    ∃ φ : Z → U, Candidate φ M V ∧
      ∀ z, ‖defect B C f g φ z‖ ≤ h * (1+h*‖B‖ + M * ‖along C g φ z‖^2) := by
  have hd := hf.pos
  obtain ⟨R, hr, hi, _⟩ := expansion_inverse (by positivity) (lower hh.le hb)
  have he : StepBounds R (euler h C) h d := ⟨hh, hu, hr, upper hh.le hd.le hs hc⟩
  obtain ⟨φ, hφ, hp⟩ := approximate hf he hm hl hv hv'
  exact ⟨φ, hφ, euler_approximation hφ hm hh hi hp⟩

end CQL.TransverseEscape
