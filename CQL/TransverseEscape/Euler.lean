module

public import CQL.TransverseEscape.Spectral
public import CQL.TransverseEscape.Bounds

/-!
# One-step estimates in the adapted inner products

December 24, Appendix A, lines 2585–2599.
An expanding lower bound gives a two-sided inverse in finite dimension.
The small-step upper bound on the complementary block is needed only for
constructing the graph.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open scoped RealInnerProductSpace

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {A : U →L[ℝ] U} {h d : ℝ}

def euler (h : ℝ) (A : U →L[ℝ] U) : U →L[ℝ] U :=
  ContinuousLinearMap.id ℝ U + h • A

theorem euler_apply (x : U) : euler h A x = x + h • A x := rfl

theorem lower (hh : 0 ≤ h) (ha : ∀ x, d*‖x‖^2 ≤ ⟪x, A x⟫) (x : U) :
    (1+d*h)*‖x‖ ≤ ‖euler h A x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  refine le_trans ?_ (real_inner_le_norm x (euler h A x))
  rw [euler_apply, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left (ha x) hh]

theorem upper (hh : 0 ≤ h) (hd : 0 ≤ d) (hs : h*‖A‖^2 ≤ d)
    (ha : ∀ x, ⟪x, A x⟫ ≤ d*‖x‖^2) :
    ‖euler h A‖ ≤ 1+2*d*h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [euler_apply, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hh,
      mul_pow]
  have hi : ‖A x‖^2 ≤ ‖A‖^2 * ‖x‖^2 := by
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (A.le_opNorm x)
  linarith only [mul_le_mul_of_nonneg_left (ha x) hh,
    mul_le_mul_of_nonneg_left hi (sq_nonneg h),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ h * ‖x‖^2 by positivity),
    show 0 ≤ d*h*‖x‖^2 by positivity, sq_nonneg (d*h*‖x‖)]

theorem expansion_inverse [FiniteDimensional ℝ U] {L : U →L[ℝ] U}
    (hd : 0 < d) (hl : ∀ x, d * ‖x‖ ≤ ‖L x‖) :
    ∃ R : U →L[ℝ] U, ‖R‖ ≤ d⁻¹ ∧ (∀ x, L (R x) = x) ∧ (∀ x, R (L x) = x) := by
  have hi : Function.Injective L.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change L x = 0 at hx
    have hh := hl x
    rw [hx, norm_zero] at hh
    by_contra hn
    exact (mul_pos hd (norm_pos_iff.mpr hn)).not_ge hh
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  refine ⟨e.symm.toContinuousLinearMap, ?_, e.apply_symm_apply, e.symm_apply_apply⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [le_inv_mul_iff₀ hd]
  exact (hl (e.symm x)).trans_eq (congrArg norm (e.apply_symm_apply x))

end CQL.TransverseEscape
