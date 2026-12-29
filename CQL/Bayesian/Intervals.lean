module

public import CQL.Bayesian.BetaUpdate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An interval for the first stick of a simplex ball

For a target probability q, the head stays within r/2 and the
remaining mass is comparable to R, even at q = 1. The tail can
therefore use a radius inversely proportional to R.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open Set
variable {q r t : ℝ}

def left (q r : ℝ) := (1-r/2)*q + r/8
def right (q r : ℝ) := (1-r/2)*q + 3*r/8
def window (q r : ℝ) := Ioo (left q r) (right q r)
def residual (q r : ℝ) := (1-q+r)/2
def radius (q r : ℝ) := r/(4*residual q r)

theorem length (q r : ℝ) : right q r - left q r = r/4 := by unfold right left; ring

theorem residual_pos (hq : q ≤ 1) (hr : 0 < r) : 0 < residual q r := by
  unfold residual
  linarith

theorem residual_le (hq : 0 ≤ q) (hr : r ≤ 1) : residual q r ≤ 1 := by
  unfold residual
  linarith

theorem radius_pos (hq : q ≤ 1) (hr : 0 < r) : 0 < radius q r :=
  div_pos hr (mul_pos (by norm_num) (residual_pos hq hr))

theorem radius_le (hq : q ≤ 1) (hr : 0 < r) : radius q r ≤ 1 := by
  rw [radius,div_le_one (by have := residual_pos hq hr; positivity)]
  unfold residual
  linarith

theorem head_estimates (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : t ∈ window q r) :
    r/8 ≤ t ∧ residual q r/4 ≤ 1-t ∧ 1-t ≤ 2*residual q r ∧ |t-q| < r/2 := by
  obtain ⟨hl,hu⟩ := ht
  change (1-r/2)*q + r/8 < t at hl
  change t < (1-r/2)*q + 3*r/8 at hu
  unfold residual
  have h₀ := mul_nonneg hq hr.le
  have h₁ := mul_nonneg (sub_nonneg.mpr hq') hr.le
  have h₂ := mul_nonneg hq (sub_nonneg.mpr hr')
  have h₃ := mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hr')
  rw [abs_lt]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem radius_cost (hq : q ≤ 1) (hr : 0 < r) :
    (2*residual q r)*radius q r = r/2 := by
  have hu := residual_pos hq hr
  unfold radius
  field_simp
  norm_num

end CQL.Bayesian.Thickness
