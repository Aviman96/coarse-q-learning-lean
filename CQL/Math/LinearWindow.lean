module

public import CQL.Math.ComplexMaximum

/-!
# A complex observation at a one-sided maximum

A decaying mode is controlled away from the initial endpoint. A growing
mode is controlled away from the final endpoint. The closed interval
formulation uses only derivatives within the interval.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Set
open Isolation

theorem scalar_window {f : ℝ → ℂ} {d z : ℂ} {T t : ℝ}
    (ht : t ∈ Icc 0 T) (hd : HasDerivWithinAt f d (Icc 0 T) t)
    (hm : IsMaxOn (fun s => ‖f s‖ ^ 2) (Icc 0 T) t)
    (hs : (z.re < 0 ∧ 0 < t) ∨ (0 < z.re ∧ t < T)) :
    |z.re| * ‖f t‖ ≤ ‖d - z * f t‖ := by
  have hdir (u : ℝ) (hu : u ∈ Icc 0 T) : (u - t) * (2 * inner ℝ (f t) d) ≤ 0 := by
    have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.norm_sq.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 T).segment_subset ht hu))
    exact h
  have ha := abs_real_inner_le_norm (f t) (d - z * f t)
  rw [inner_sub_right,scalar_inner] at ha
  by_cases h : ‖f t‖ = 0
  · rw [h,mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
  rw [show ‖f t‖ * (|z.re| * ‖f t‖) = |z.re| * ‖f t‖ ^ 2 by ring]
  refine le_trans ?_ ha
  rcases hs with ⟨hz,ht'⟩ | ⟨hz,ht'⟩
  · have hi : 0 ≤ inner ℝ (f t) d := by
      by_contra! hneg
      exact (not_lt.mpr (hdir 0 (left_mem_Icc.mpr (ht.1.trans ht.2))))
        (mul_pos_of_neg_of_neg (sub_neg.mpr ht') (mul_neg_of_pos_of_neg two_pos hneg))
    rw [abs_of_neg hz,neg_mul]
    exact (by linarith : -(z.re * ‖f t‖ ^ 2) ≤ inner ℝ (f t) d - z.re * ‖f t‖ ^ 2).trans
      (le_abs_self _)
  · have hi : inner ℝ (f t) d ≤ 0 := by
      by_contra! hpos
      exact (not_lt.mpr (hdir T (right_mem_Icc.mpr (ht.1.trans ht.2))))
        (mul_pos (sub_pos.mpr ht') (mul_pos two_pos hpos))
    rw [abs_of_pos hz]
    exact (by linarith : z.re * ‖f t‖ ^ 2 ≤ -(inner ℝ (f t) d - z.re * ‖f t‖ ^ 2)).trans
      (neg_le_abs _)

end CQL.LinearStability
