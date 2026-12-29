module

public import CQL.PeriodRegion.Contour

/-!
# The two logarithms on an arc crossing the origin

Use the principal logarithm when the test point is to the left
of the crossing, and the opposite cut when it is to the right.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology
variable {γ : ℝ → ℂ} {a b c : ℝ} {y z : ℂ}

structure Crossing (γ : ℝ → ℂ) (a b c : ℝ) : Prop where
  continuous : Continuous γ
  left : a < 0
  right : 0 < b
  order : b ≤ c
  center : γ 0 = 0
  closed : γ c = γ a
  down : ∀ t ∈ Ico a 0, (γ t).im < 0
  up : ∀ t ∈ Ioc 0 b, 0 < (γ t).im
  avoids : ∀ t ∈ Icc b c, γ t ≠ 0

namespace Crossing
variable (h : Crossing γ a b c)
include h

theorem transverse {t : ℝ} (ht : t ∈ Icc a b) (hn : t ≠ 0) : (γ t).im ≠ 0 := by
  rcases hn.lt_or_gt with he | he
  · exact (h.down t ⟨ht.1,he⟩).ne
  · exact (h.up t ⟨he,ht.2⟩).ne'

theorem missed {t r : ℝ} (hr : r ≠ 0) (ht : t ∈ Icc a b) : γ t ≠ (r:ℂ) := by
  by_cases he : t = 0
  · rw [he,h.center]
    exact (Complex.ofReal_ne_zero.mpr hr).symm
  · exact fun hz => h.transverse ht he (by rw [hz]; rfl)

theorem left_change {r : ℝ} (hr : r < 0) :
    inc γ a b r = Complex.log (γ b - r) - Complex.log (γ a - r) := by
  refine inc_slit h.continuous (h.left.trans h.right).le ?_
  intro t ht
  rw [Complex.mem_slitPlane_iff]
  by_cases he : t = 0
  · left
    simp [he,h.center,hr]
  · right
    simpa using h.transverse ht he

theorem right_change {r : ℝ} (hr : 0 < r) :
    inc γ a b r = Complex.log (-(γ b - r)) - Complex.log (-(γ a - r)) := by
  refine inc_opposite h.continuous (h.left.trans h.right).le ?_
  intro t ht
  rw [Complex.mem_slitPlane_iff]
  by_cases he : t = 0
  · left
    simp [he,h.center,hr]
  · right
    simpa using h.transverse ht he

theorem different :
    (Complex.log (γ b) - Complex.log (γ a) + inc γ b c 0).im ≠
    (Complex.log (-γ b) - Complex.log (-γ a) + inc γ b c 0).im := by
  have ha := h.down a (left_mem_Ico.mpr h.left)
  have hb := h.up b (right_mem_Ioc.mpr h.right)
  simp only [Complex.add_im,Complex.sub_im,Complex.log_im,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos hb,Complex.arg_neg_eq_arg_add_pi_of_im_neg ha]
  linarith [Real.pi_pos]

end Crossing
end CQL.PeriodRegion
