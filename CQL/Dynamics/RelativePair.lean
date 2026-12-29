module

public import CQL.Dynamics.LocalSpectrum
import Mathlib.Tactic.Linarith

/-!
# Signs for a pair of relative roots

No simplicity or reality assumption is imposed on the two roots.
For a nonreal pair, reality of both coefficients forces equal real
parts and opposite imaginary parts.
-/

@[expose] public section
noncomputable section
namespace CQL.ThreeClass

structure Pair (t d : ℝ) (z w : ℂ) : Prop where
  sum : z + w = (t : ℂ)
  prod : z * w = (d : ℂ)
  left : z.re ≠ 0
  right : w.re ≠ 0

namespace Pair
variable {t d : ℝ} {z w : ℂ} (h : Pair t d z w)
include h

theorem trace : t = z.re + w.re := by
  simpa only [Complex.ofReal_re, Complex.add_re] using congrArg Complex.re h.sum.symm

theorem determinant : d = z.re * w.re + z.im ^ 2 := by
  have hs := congrArg Complex.im h.sum
  have hp := congrArg Complex.re h.prod
  simp only [Complex.ofReal_im, Complex.add_im] at hs
  simp only [Complex.ofReal_re, Complex.mul_re] at hp
  rw [show w.im = -z.im by linarith] at hp
  nlinarith

theorem different_real_parts (hzw : z.re ≠ w.re) :
    z.im = 0 ∧ w.im = 0 ∧ d = z.re * w.re := by
  have hs := congrArg Complex.im h.sum
  have hp := congrArg Complex.im h.prod
  simp only [Complex.ofReal_im, Complex.add_im] at hs
  simp only [Complex.ofReal_im, Complex.mul_im] at hp
  rw [show w.im = -z.im by linarith] at hp
  have hz : z.im = 0 := (mul_eq_zero.mp
    (show (z.re - w.re) * z.im = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr hzw)
  exact ⟨hz, by linarith, by rw [h.determinant, hz]; simp⟩

theorem signs :
    (d > 0 ∧ t < 0 ∧ z.re < 0 ∧ w.re < 0) ∨
    (d < 0 ∧ z.im = 0 ∧ w.im = 0 ∧
      ((z.re < 0 ∧ 0 < w.re) ∨ (0 < z.re ∧ w.re < 0))) ∨
    (d > 0 ∧ t > 0 ∧ z.re > 0 ∧ w.re > 0) := by
  rw [h.trace]
  rcases h.left.lt_or_gt with hn | hp <;> rcases h.right.lt_or_gt with hn' | hp'
  · exact .inl ⟨h.determinant.symm ▸ add_pos_of_pos_of_nonneg
      (mul_pos_of_neg_of_neg hn hn') (sq_nonneg _), add_neg hn hn', hn, hn'⟩
  · obtain ⟨hz, hw, he⟩ := h.different_real_parts (hn.trans hp').ne
    exact .inr (.inl ⟨he.symm ▸ mul_neg_of_neg_of_pos hn hp', hz, hw, .inl ⟨hn, hp'⟩⟩)
  · obtain ⟨hz, hw, he⟩ := h.different_real_parts (hn'.trans hp).ne'
    exact .inr (.inl ⟨he.symm ▸ mul_neg_of_pos_of_neg hp hn', hz, hw, .inr ⟨hp, hn'⟩⟩)
  · exact .inr (.inr ⟨h.determinant.symm ▸ add_pos_of_pos_of_nonneg
      (mul_pos hp hp') (sq_nonneg _), add_pos hp hp', hp, hp'⟩)

theorem stable :
    (∀ y ∈ ({z, w} : Multiset ℂ), y.re < 0) ↔ 0 < d ∧ t < 0 := by
  have he : (∀ y ∈ ({z, w} : Multiset ℂ), y.re < 0) ↔ z.re < 0 ∧ w.re < 0 := by simp
  rw [he]
  rcases h.signs with ⟨hd, ht, hz, hw⟩ | ⟨hd, _, _, hzw⟩ | ⟨_, ht, hz, _⟩
  · exact iff_of_true ⟨hz, hw⟩ ⟨hd, ht⟩
  · apply iff_of_false _ (fun h => hd.not_gt h.1)
    rintro ⟨hz, hw⟩
    exact hzw.elim (fun h => hw.not_gt h.2) (fun h => hz.not_gt h.1)
  · exact iff_of_false (fun h => hz.not_gt h.1) (fun h => ht.not_gt h.2)

theorem saddle (hd : d < 0) : unstableRootCount {z, w} = 1 := by
  rcases h.signs with ⟨hp, _⟩ | ⟨_, _, _, ⟨hz, hw⟩ | ⟨hz, hw⟩⟩ | ⟨hp, _⟩
  · exact (hd.not_gt hp).elim
  · simp [unstableRootCount, Multiset.filter_singleton, hz.not_gt, hw]
  · simp [unstableRootCount, Multiset.filter_singleton, hz, hw.not_gt]
  · exact (hd.not_gt hp).elim

theorem positive (hd : 0 < d) (ht : 0 ≤ t) :
    0 < t ∧ 0 < z.re ∧ 0 < w.re ∧ unstableRootCount {z, w} = 2 := by
  rcases h.signs with ⟨_, hn, _⟩ | ⟨hn, _⟩ | ⟨_, hp, hz, hw⟩
  · exact (hn.not_ge ht).elim
  · exact (hn.not_gt hd).elim
  · exact ⟨hp, hz, hw, by simp [unstableRootCount, Multiset.filter_singleton, hz, hw]⟩

end Pair
end CQL.ThreeClass
