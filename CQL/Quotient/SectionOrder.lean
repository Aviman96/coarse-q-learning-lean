module

public import CQL.Quotient.Secants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consecutive hits of a transverse section

For the deterministic planar argument in E.5, December 24, p. 102.
A strict middle maximum would force opposite signs for the same
alternating sum of the four corner values of the logarithm of secants.
The proof uses only absence of a self-intersection and the directions
of the three crossings.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.PlanarLimit

private def cross (z w : ℂ) : ℝ := z.im * w.re - z.re * w.im
private def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

private theorem signs {x y z w : ℂ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hx : Complex.exp x = c • z) (hy : Complex.exp y = d • w) :
    (0 < (Complex.exp (x-y)).im ↔ 0 < cross z w) ∧
    ((Complex.exp (x-y)).im < 0 ↔ cross z w < 0) ∧
    (Complex.exp (x-y) ∈ Complex.slitPlane ↔ 0 < dot z w ∨ cross z w ≠ 0) := by
  let k := c * d / Complex.normSq (Complex.exp y)
  have hk : 0 < k := div_pos (mul_pos hc hd)
    (Complex.normSq_pos.mpr (Complex.exp_ne_zero y))
  have hi : (Complex.exp (x-y)).im = k * cross z w := by
    rw [Complex.exp_sub, Complex.div_im]
    simp only [k, cross, hx, hy, Complex.smul_im, Complex.smul_re, smul_eq_mul]
    ring
  have hr : (Complex.exp (x-y)).re = k * dot z w := by
    rw [Complex.exp_sub, Complex.div_re]
    simp only [k, dot, hx, hy, Complex.smul_im, Complex.smul_re, smul_eq_mul]
    ring
  rw [Complex.mem_slitPlane_iff, hi, hr, mul_pos_iff_of_pos_left hk,
    show k * cross z w < 0 ↔ cross z w < 0 by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hk (b := cross z w) (c := 0)),
    mul_pos_iff_of_pos_left hk]
  simp [hk.ne']

private theorem slit {x a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hab : a.re < b.re)
    (h : x.im = 0 → x.re ∉ Icc a.re b.re) :
    0 < dot (a-x) (b-x) ∨ cross (a-x) (b-x) ≠ 0 := by
  by_cases hx : x.im = 0
  · left
    simp only [dot, Complex.sub_re, Complex.sub_im, ha, hb, hx, sub_zero, mul_zero, add_zero]
    rcases not_and_or.mp (h hx) with hl | hr
    · have hlt : x.re < a.re := lt_of_not_ge hl
      exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (hlt.trans hab))
    · have hgt : b.re < x.re := lt_of_not_ge hr
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hab.trans hgt)) (sub_neg.mpr hgt)
  · right
    have e : cross (a-x) (b-x) = -x.im * (b.re - a.re) := by
      simp only [cross, Complex.sub_re, Complex.sub_im, ha, hb]
      ring
    rw [e]
    exact mul_ne_zero (neg_ne_zero.mpr hx) (sub_ne_zero.mpr hab.ne')

private theorem slit' {x a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) (hab : a.re < b.re)
    (h : x.im = 0 → x.re ∉ Icc a.re b.re) :
    0 < dot (x-b) (x-a) ∨ cross (x-b) (x-a) ≠ 0 := by
  have h₁ : dot (x-b) (x-a) = dot (a-x) (b-x) := by
    simp only [dot, Complex.sub_re, Complex.sub_im]
    ring
  have h₂ : cross (x-b) (x-a) = -cross (a-x) (b-x) := by
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  rw [h₁,h₂, neg_ne_zero]
  exact slit ha hb hab h

/-- In coordinates where the closed transverse section is horizontal,
consecutive upward crossings cannot have a strict middle maximum. Only
the subsegments between the necessary pairs of points must be avoided. -/
theorem no_middle_maximum {γ v : ℝ → ℂ} {s t u : ℝ}
    (hst : s < t) (htu : t < u) (hv : Continuous v)
    (hd : ∀ x ∈ Icc s u, HasDerivAt γ (v x) x)
    (hi : InjOn γ (Icc s u))
    (hs : (γ s).im = 0) (ht : (γ t).im = 0) (hu : (γ u).im = 0)
    (hs' : ∀ᶠ a in 𝓝[>] s, 0 < (γ a).im)
    (ht' : 0 < (v t).im) (hu' : ∀ᶠ b in 𝓝[<] u, (γ b).im < 0)
    (h₁ : ∀ a ∈ Ioo s t, (γ a).im = 0 → (γ a).re ∉ Icc (γ u).re (γ t).re)
    (h₂ : ∀ b ∈ Ioo t u, (γ b).im = 0 → (γ b).re ∉ Icc (γ s).re (γ t).re)
    (hl : (γ s).re < (γ t).re) (hr : (γ u).re < (γ t).re) : False := by
  have hn : v t ≠ 0 := fun h => ht'.ne' (congrArg Complex.im h)
  obtain ⟨L,hL,hmid,he⟩ := secant_log hst htu hv hd hi hn
  let f (a : ℝ) := L (a,u) - L (a,t)
  let g (b : ℝ) := L (t,b) - L (s,b)
  have huL := he t (right_mem_Icc.mpr hst.le) u (right_mem_Icc.mpr htu.le) htu
  have hsL := he s (left_mem_Icc.mpr hst.le) t (left_mem_Icc.mpr htu.le) hst
  have hf : 0 < (Complex.exp (f t)).im := by
    apply (signs (inv_pos.mpr (sub_pos.mpr htu)) zero_lt_one huL
      (hmid.trans (one_smul ℝ _).symm)).1.mpr
    simp only [cross, Complex.sub_im, Complex.sub_re, ht, hu, sub_zero, zero_mul, zero_sub]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hr) ht')
  have hg : 0 < (Complex.exp (g t)).im := by
    apply (signs zero_lt_one (inv_pos.mpr (sub_pos.mpr hst))
      (hmid.trans (one_smul ℝ _).symm) hsL).1.mpr
    simp only [cross, Complex.sub_im, Complex.sub_re, ht, hs, sub_zero, mul_zero]
    exact mul_pos ht' (sub_pos.mpr hl)
  have left (a : ℝ) (ha : a ∈ Ioo s t) :
      Complex.exp (f a) ∈ Complex.slitPlane ∧
      (0 < (γ a).im → (Complex.exp (f a)).im < 0) := by
    have h := signs (inv_pos.mpr (sub_pos.mpr (ha.2.trans htu)))
      (inv_pos.mpr (sub_pos.mpr ha.2))
      (he a (Ioo_subset_Icc_self ha) u (right_mem_Icc.mpr htu.le) (ha.2.trans htu))
      (he a (Ioo_subset_Icc_self ha) t (left_mem_Icc.mpr htu.le) ha.2)
    refine ⟨h.2.2.mpr (slit hu ht hr (h₁ a ha)), fun hpos => h.2.1.mpr ?_⟩
    have hx := mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) (sub_pos.mpr hr)
    simp only [cross, Complex.sub_re, Complex.sub_im, hu, ht]
    linarith only [hx]
  have right (b : ℝ) (hb : b ∈ Ioo t u) :
      Complex.exp (g b) ∈ Complex.slitPlane ∧
      ((γ b).im < 0 → (Complex.exp (g b)).im < 0) := by
    have h := signs (inv_pos.mpr (sub_pos.mpr hb.1))
      (inv_pos.mpr (sub_pos.mpr (hst.trans hb.1)))
      (he t (right_mem_Icc.mpr hst.le) b (Ioo_subset_Icc_self hb) hb.1)
      (he s (left_mem_Icc.mpr hst.le) b (Ioo_subset_Icc_self hb) (hst.trans hb.1))
    refine ⟨h.2.2.mpr (slit' hs ht hl (h₂ b hb)), fun hneg => h.2.1.mpr ?_⟩
    have hx := mul_neg_of_neg_of_pos hneg (sub_pos.mpr hl)
    simp only [cross, Complex.sub_re, Complex.sub_im, hs, ht]
    linarith only [hx]
  have hfs : (f s).im < (f t).im := by
    apply angle_increase (S := Ioc s t) (l := 𝓝[>] s) (by unfold f; fun_prop)
      isPreconnected_Ioc (right_mem_Ioc.mpr hst) _ hf nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hst, hs'] with a ha hpos
      exact ⟨Ioo_subset_Ioc_self ha, (left a ha).2 hpos⟩
    · intro a ha
      rcases ha.2.eq_or_lt with rfl | hlt
      · exact Complex.mem_slitPlane_iff.mpr (.inr hf.ne')
      · exact (left a ⟨ha.1,hlt⟩).1
  have hgu : (g u).im < (g t).im := by
    apply angle_increase (S := Ico t u) (l := 𝓝[<] u) (by unfold g; fun_prop)
      isPreconnected_Ico (left_mem_Ico.mpr htu) _ hg nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT htu, hu'] with b hb hneg
      exact ⟨Ioo_subset_Ico_self hb, (right b hb).2 hneg⟩
    · intro b hb
      rcases hb.1.eq_or_lt with rfl | hlt
      · exact Complex.mem_slitPlane_iff.mpr (.inr hg.ne')
      · exact (right b ⟨hlt,hb.2⟩).1
  simp only [f,g,Complex.sub_im] at hfs hgu
  linarith

end CQL.PlanarLimit
