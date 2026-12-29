module

public import CQL.SparseBox.LogJump
public import CQL.SparseBox.Separator

/-!
# Simultaneous zeros of three sparse equations in a box

Appendix B.1 of the December 24 manuscript, lines 3230–3255, physical pages
66–67. A continuous logarithm along the third coordinate would separate two
parts of the zero set of the second equation if the system had no solution.
This proof works for arbitrary continuous residuals with the specified signs.
-/

@[expose] public section
noncomputable section

open Set
open scoped unitInterval Real
namespace CQL.SparseBox

/-- Sign data on the box with half-widths a, b, b. The two end faces
require positivity only at simultaneous zeros of the last two equations. -/
structure Signs (a b : ℝ) (T : ℝ → ℝ → ℝ → ℝ) (X Y : ℝ → ℝ → ℝ) : Prop where
  lateral : ∀ t x y, |t| ≤ a → |x| ≤ b → |y| ≤ b →
    |x| = b ∨ |y| = b → T t x y < 0
  ends : ∀ t x y, |t| = a → |x| ≤ b → |y| ≤ b →
    X t x = 0 → Y t y = 0 → 0 < T t x y
  xLower : 0 < X a (-b)
  xUpper : X a b < 0
  yLower : 0 < Y a (-b)
  yUpper : Y a b < 0
  yLowerNeg : Y (-a) (-b) < 0
  yUpperNeg : 0 < Y (-a) b

variable {a b : ℝ} {T : ℝ → ℝ → ℝ → ℝ} {X Y : ℝ → ℝ → ℝ}

/-- The sign conditions exclude every boundary zero. -/
theorem Signs.interior (h : Signs a b T X Y) {t x y : ℝ}
    (ht : |t| ≤ a) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (eT : T t x y = 0) (eX : X t x = 0) (eY : Y t y = 0) :
    |t| < a ∧ |x| < b ∧ |y| < b :=
  ⟨ht.lt_of_ne (fun he => (h.ends t x y he hx hy eX eY).ne' eT),
    hx.lt_of_ne (fun he => (h.lateral t x y ht hx hy (Or.inl he)).ne eT),
    hy.lt_of_ne (fun he => (h.lateral t x y ht hx hy (Or.inr he)).ne eT)⟩

/-- A simultaneous zero exists without any smoothness, transversality or
uniqueness assumption on the edge or interior zeros. -/
theorem exists_zero (ha : 0 < a) (hb : 0 < b)
    (hT : ContinuousOn (fun z : ℝ × ℝ × ℝ => T z.1 z.2.1 z.2.2)
      (Icc (-a,-b,-b) (a,b,b)))
    (hX : ContinuousOn (fun z : ℝ × ℝ => X z.1 z.2) (Icc (-a,-b) (a,b)))
    (hY : ContinuousOn (fun z : ℝ × ℝ => Y z.1 z.2) (Icc (-a,-b) (a,b)))
    (h : Signs a b T X Y) :
    ∃ t x y, |t| < a ∧ |x| < b ∧ |y| < b ∧ T t x y = 0 ∧ X t x = 0 ∧ Y t y = 0 := by
  by_contra hnone
  let Z := zeroSection a b (fun z => X z.1 z.2)
  have ht (z : Z) : |z.val.1| ≤ a := abs_le.mpr ⟨z.property.1.1.1, z.property.1.2.1⟩
  have hx (z : Z) : |z.val.2| ≤ b := abs_le.mpr ⟨z.property.1.1.2, z.property.1.2.2⟩
  have hzero (z : Z) : X z.val.1 z.val.2 = 0 := z.property.2
  let y (s : I) := -b + (2 * b) * s.val
  have cy : Continuous y := by unfold y; fun_prop
  have y₀ : y 0 = -b := by simp [y]
  have y₁ : y 1 = b := by simp [y]; ring
  have hy (s : I) : |y s| ≤ b := by
    apply abs_le.mpr
    unfold y
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) s.property.1)
    · linarith [mul_le_of_le_one_right (by positivity : 0 ≤ 2 * b) s.property.2]
  let P (q : I × Z) : ℂ :=
    ⟨-T q.2.val.1 q.2.val.2 (y q.1), Y q.2.val.1 (y q.1)⟩
  have hc : Continuous P := by
    have ct := hT.comp_continuous (f := fun q : I × Z => (q.2.val.1, q.2.val.2, y q.1))
      (by fun_prop) (fun q =>
        ⟨⟨q.2.property.1.1.1,q.2.property.1.1.2,(abs_le.mp (hy q.1)).1⟩,
          ⟨q.2.property.1.2.1,q.2.property.1.2.2,(abs_le.mp (hy q.1)).2⟩⟩)
    have cv := hY.comp_continuous (f := fun q : I × Z => (q.2.val.1, y q.1))
      (by fun_prop) (fun q =>
        ⟨⟨q.2.property.1.1.1,(abs_le.mp (hy q.1)).1⟩,
          ⟨q.2.property.1.2.1,(abs_le.mp (hy q.1)).2⟩⟩)
    exact Complex.equivRealProdCLM.symm.continuous.comp (ct.neg.prodMk cv)
  have hn : ∀ q, P q ≠ 0 := by
    rintro ⟨s,z⟩ he
    have eT : T z.val.1 z.val.2 (y s) = 0 := neg_eq_zero.mp (congrArg Complex.re he)
    have eY : Y z.val.1 (y s) = 0 := congrArg Complex.im he
    obtain ⟨t',x',y'⟩ := h.interior (ht z) (hx z) (hy s) eT (hzero z) eY
    exact hnone ⟨_,_,_,t',x',y',eT,hzero z,eY⟩
  have side (s : I) (z : Z) (he : |z.val.2| = b ∨ |y s| = b) :
      P (s,z) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl
      (neg_pos.mpr (h.lateral _ _ _ (ht z) (hx z) (hy s) he)))
  have ends (z : Z) (he : |z.val.1| = a) (s : I) : -P (s,z) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero]
    change 0 < - -T z.val.1 z.val.2 (y s) ∨ Y z.val.1 (y s) ≠ 0
    rw [neg_neg]
    exact or_iff_not_imp_right.mpr (fun e => h.ends _ _ _ he (hx z) (hy s) (hzero z)
      (not_not.mp e))
  obtain ⟨w,hw,hwne,hw₀,hwPos,hwNeg⟩ := exists_log_jump P hc hn
    (fun z => side 0 z (Or.inr (by rw [y₀, abs_neg, abs_of_pos hb])))
    (fun z => side 1 z (Or.inr (by rw [y₁, abs_of_pos hb])))
  have high (z : Z) (he : z.val.1 = a) : π < w z := by
    have hj := hwPos z (ends z (by rw [he, abs_of_pos ha]))
      (by simpa only [P, he, y₀] using h.yLower)
      (by simpa only [P, he, y₁] using h.yUpper)
    linarith [Real.pi_pos]
  have low (z : Z) (he : z.val.1 = -a ∨ z.val.2 = -b ∨ z.val.2 = b) : w z < π := by
    rcases he with he|he
    · have hj := hwNeg z (ends z (by rw [he, abs_neg, abs_of_pos ha]))
        (by simpa only [P, he, y₀] using h.yLowerNeg)
        (by simpa only [P, he, y₁] using h.yUpperNeg)
      linarith [Real.pi_pos]
    · have hx' : |z.val.2| = b := by
        rcases he with h'|h' <;> simp [h', abs_of_pos hb]
      rw [hw₀ z (fun s => side s z (Or.inl hx'))]
      exact Real.pi_pos
  obtain ⟨z,hz⟩ := zeroSection_intermediate ha hb hX h.xLower h.xUpper hw high low
  exact hwne z hz

end CQL.SparseBox
