module

public import CQL.Math.LinearFactors
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith

/-!
# Scalar Euler estimates on both sides of the imaginary axis

A common step-size restriction suffices for each finite list of
characteristic roots. There is no simplicity or diagonalizability condition.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter
open scoped Topology

def Damped (z : ℂ) (a : ℝ) : Prop :=
  z.re < 0 → a * ‖z‖^2 ≤ -z.re

theorem damped_near (z : ℂ) : ∀ᶠ a : ℝ in 𝓝 0, Damped z a := by
  by_cases h : z.re < 0
  · have ht : Tendsto (fun a : ℝ => a * ‖z‖^2) (𝓝 0) (𝓝 0) := by
      simpa using (show Tendsto (fun a : ℝ => a) (𝓝 0) (𝓝 0) from tendsto_id).mul_const (‖z‖^2)
    exact (ht.eventually (gt_mem_nhds (neg_pos.mpr h))).mono fun _ ha _ => le_of_lt ha
  exact Eventually.of_forall fun _ h' => (h h').elim

theorem euler_growth (z : ℂ) (a : ℝ) : 1 + a * z.re ≤ ‖1 + (a : ℂ) * z‖ := by
  simpa using Complex.re_le_norm (1 + (a : ℂ) * z)

theorem euler_square (z : ℂ) (a : ℝ) :
    ‖1 + (a : ℂ) * z‖^2 = 1 + 2 * a * z.re + a^2 * ‖z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem euler_decay {z : ℂ} {a : ℝ} (hz : z.re < 0) (ha : 0 ≤ a) (hd : Damped z a) :
    ‖1 + (a : ℂ) * z‖ ≤ 1 - a * (|z.re|/2) := by
  have he := mul_le_mul_of_nonneg_left (hd hz) ha
  rw [abs_of_neg hz]
  nlinarith only [he,euler_square z a,sq_nonneg (‖1 + (a : ℂ) * z‖ - 1)]

theorem scalar_step {z u v e : ℂ} {a M : ℝ}
    (ha : 0 < a) (hd : Damped z a)
    (hs : v = (1 + (a : ℂ) * z) * u + (a : ℂ) * e) (he : ‖e‖ ≤ M)
    (h : (z.re < 0 ∧ ‖u‖ ≤ ‖v‖) ∨ (0 < z.re ∧ ‖v‖ ≤ ‖u‖)) :
    |z.re|/2 * max ‖u‖ ‖v‖ ≤ M := by
  have hae : ‖(a : ℂ) * e‖ ≤ a * M := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left he ha.le
  apply le_of_mul_le_mul_left _ ha
  rcases h with ⟨hz,hu⟩ | ⟨hz,hv⟩
  · rw [max_eq_right hu]
    have hb := calc
      ‖v‖ ≤ ‖(1 + (a : ℂ) * z) * u‖ + ‖(a : ℂ) * e‖ :=
        by rw [hs]; exact norm_add_le _ _
      _ ≤ (1 - a * (|z.re|/2)) * ‖v‖ + a * M := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul (euler_decay hz ha.le hd) hu (norm_nonneg _)
          ((norm_nonneg _).trans (euler_decay hz ha.le hd))) hae
    linarith
  rw [max_eq_left hv,abs_of_pos hz]
  have hb := calc
    (1 + a * z.re) * ‖u‖ ≤ ‖(1 + (a : ℂ) * z) * u‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (euler_growth z a) (norm_nonneg _)
    _ = ‖v - (a : ℂ) * e‖ := by rw [hs,add_sub_cancel_right]
    _ ≤ ‖v‖ + ‖(a : ℂ) * e‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + a * M := add_le_add hv hae
  linarith [mul_nonneg (mul_nonneg ha.le hz.le) (norm_nonneg u)]

end CQL.Avoidance
