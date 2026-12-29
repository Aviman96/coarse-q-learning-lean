module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The local Euler truncation estimate on a compact region of an autonomous
ODE, using a uniform bound on the field and its Lipschitz constant there. -/

@[expose] public section
noncomputable section
open Set

namespace CQL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bound on velocity over an entire compact time interval bounds displacement
between any two times in it, in either order. -/
theorem ode_displacement {F : E → E} {y : ℝ → E} {T B : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc 0 T, ‖F (y t)‖ ≤ B) {a b : ℝ} (ha : a ∈ Icc 0 T) (hb' : b ∈ Icc 0 T) :
    ‖y b-y a‖ ≤ B*|b-a| :=
  (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb ha hb'

/-- The one-step Euler difference of an exact solution is bounded by L B times
the square of the elapsed time. The constants only evaluate the field on the
portion of the solution in the specified interval. -/
theorem ode_euler_error {F : E → E} {y : ℝ → E} {T B L : ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (F (y t)) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc 0 T, ‖F (y t)‖ ≤ B) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hlip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖F (y t)-F (y s)‖ ≤ L*‖y t-y s‖)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ T) :
    ‖y b - y a - (b-a) • F (y a)‖ ≤ (b-a)*(L*B*(b-a)) := by
  let r (t : ℝ) := y t - (t-a) • F (y a)
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha ht
  have hd' (t : ℝ) (hx : t ∈ Icc a b) : HasDerivWithinAt r (F (y t)-F (y a)) (Icc a b) t := by
    have hu := (((hasDerivAt_id t).sub_const a).smul_const (F (y a))).hasDerivWithinAt (s := Icc a b)
    simpa [r, Pi.sub_def] using ((hd t (hsub hx)).mono hsub).sub hu
  have hbound (t : ℝ) (hx : t ∈ Icc a b) : ‖F (y t)-F (y a)‖ ≤ L*B*(b-a) := by
    have ha' : a ∈ Icc 0 T := ⟨ha,hab.trans ht⟩
    have hy := ode_displacement hd hb ha' (hsub hx)
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hy
    calc
      _ ≤ L * (B*(t-a)) := (hlip _ ha' _ (hsub hx)).trans (mul_le_mul_of_nonneg_left hy hL)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) (mul_nonneg hL hB)
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd' hbound
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simp only [r, sub_self, zero_smul, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  rw [sub_right_comm, mul_comm (b-a)]
  exact h

end CQL
