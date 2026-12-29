module

public import CQL.Wine.Outer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low singleton payoffs, the intermediate root

On [1/4,1/2], the derivative of the log odds is at most 6 and
the valuation gap has derivative at least 1/2. At high sensitivity
the difference of the scaled gap and log odds is strictly increasing.
This gives uniqueness on a fixed interval around the interior limit,
without a local implicit-function assumption.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Set

variable {q : ℝ} {β : Sensitivity}

def logResidual (β : Sensitivity) (q : ℝ) :=
  β * gap 0 q - (Real.log q - Real.log (1-q))

theorem logResidual_zero (hq : q ∈ Ioo (0:ℝ) 1) :
    logResidual β q = 0 ↔ Root 0 β q := by
  have hh := sub_pos.mpr hq.2
  have he : Real.sigmoid (Real.log q - Real.log (1-q)) = q := by
    rw [← Real.log_div hq.1.ne' hh.ne', Real.sigmoid_def, Real.exp_neg,
      Real.exp_log (div_pos hq.1 hh), inv_div]
    field_simp [hq.1.ne']
    ring
  rw [logResidual, sub_eq_zero, ← Real.sigmoid_inj, he]
  rfl

theorem middle_unit (hq : q ∈ Icc (1/4:ℝ) (1/2)) : q ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [hq.1], by linarith [hq.2]⟩

theorem logResidual_derivative (β : Sensitivity) (hq : q ∈ Icc (1/4:ℝ) (1/2)) :
    HasDerivAt (logResidual β) (β * slope 0 q - (1/q + 1/(1-q))) q := by
  have h₀ : q ≠ 0 := by linarith [hq.1]
  have h₁ : 1 - q ≠ 0 := by linarith [hq.2]
  have hg := (gap_derivative 0 (middle_unit hq)).const_mul (β:ℝ)
  have hl := Real.hasDerivAt_log h₀
  have hr := ((hasDerivAt_id' q).const_sub 1).log h₁
  refine (hg.sub (hl.sub hr)).congr_deriv ?_
  ring

theorem middle_strictMono (h : Large β) : StrictMonoOn (logResidual β) (Icc (1/4) (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hx => (logResidual_derivative β hx).continuousAt.continuousWithinAt)
  intro x hx
  have hm := interior_subset hx
  rw [(logResidual_derivative β hm).deriv]
  have h₁ : 1 / x ≤ 4 := by rw [div_le_iff₀ (by linarith [hm.1])]; linarith [hm.1]
  have h₂ : 1 / (1-x) ≤ 2 := by rw [div_le_iff₀ (by linarith [hm.2])]; linarith [hm.2]
  have hs := (low_slope_bounds (middle_unit hm)).1
  linarith [mul_le_mul_of_nonneg_left hs β.coe_nonneg, h.1]

theorem middle_positive (h : Large β) (hq : q ∈ Icc (1/4:ℝ) (1/2)) :
    0 < eigen 0 β q := by
  have h₁ : (1:ℝ)/8 ≤ q * (1-q) := by
    have hh := mul_le_mul hq.1 (show (1:ℝ)/2 ≤ 1-q by linarith [hq.2])
      (by norm_num) (by linarith [hq.1])
    linarith
  have h₂ : 4 < gain β q := by
    unfold gain
    rw [mul_assoc]
    linarith [mul_le_mul_of_nonneg_left h₁ β.coe_nonneg, h.1]
  have hs := (low_slope_bounds (middle_unit hq)).1
  unfold eigen
  linarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ gain β q)]

end CQL.Wine
