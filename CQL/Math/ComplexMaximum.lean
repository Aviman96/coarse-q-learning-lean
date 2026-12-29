module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A single hyperbolic factor at a maximum of a complex observation

Use a two-sided derivative at the maximum. The sign of the real part
is unrestricted. There is no requirement that the eigenvalue be real.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation

theorem scalar_inner (w z : ℂ) : inner ℝ w (z * w) = z.re * ‖w‖ ^ 2 := by
  change (inner ℂ w (z • w)).re = _
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
  change (z * (‖w‖ : ℂ) ^ 2).re = _
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem scalar_estimate {f : ℝ → ℂ} {d z : ℂ} (hd : HasDerivAt f d 0)
    (hm : IsLocalMax (fun t => ‖f t‖ ^ 2) 0) :
    |z.re| * ‖f 0‖ ≤ ‖d - z * f 0‖ := by
  have he : inner ℝ (f 0) d = 0 :=
    (mul_eq_zero.mp (hm.hasDerivAt_eq_zero hd.norm_sq)).resolve_left two_ne_zero
  have ha := abs_real_inner_le_norm (f 0) (d - z * f 0)
  rw [inner_sub_right,he,zero_sub,abs_neg,scalar_inner,abs_mul,abs_of_nonneg (sq_nonneg ‖f 0‖)] at ha
  by_cases h : ‖f 0‖ = 0
  · rw [h,mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  rw [show ‖f 0‖ * (|z.re| * ‖f 0‖) = |z.re| * ‖f 0‖ ^ 2 by ring]
  exact ha

end CQL.Isolation
