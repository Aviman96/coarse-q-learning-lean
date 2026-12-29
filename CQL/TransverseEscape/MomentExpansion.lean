module

public import CQL.TransverseEscape.MomentSteps

/-!
# Conditional second- and fourth-moment recursions

December 24, Appendix A, physical p. 59, lines 2627–2652.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace CQL.TransverseEscape

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
variable {P : Measure Ω} {F : Filtration ℕ mΩ} {n k j : ℕ} {D : ℕ → Ω → E} {K : ℝ}

variable [InnerProductSpace ℝ E]

namespace MomentProof

/-- After expanding the square, `2⟪m,d⟫ ‖d‖² ≤ ⟪m,d⟫² + ‖d‖⁴` leaves
only a quadratic term controlled by Cauchy–Schwarz. -/
theorem norm_add_fourth (m d : E) :
    ‖m + d‖ ^ 4 ≤ ‖m‖ ^ 4 + ⟪(4 * ‖m‖ ^ 2) • m, d⟫ +
      8 * (‖m‖ ^ 2 * ‖d‖ ^ 2) + 3 * ‖d‖ ^ 4 := by
  have hs : ⟪m, d⟫ ^ 2 ≤ (‖m‖ * ‖d‖) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm m d) 2
  rw [show ‖m + d‖ ^ 4 = (‖m + d‖ ^ 2) ^ 2 by ring, norm_add_sq_real, real_inner_smul_left]
  linarith only [hs, sq_nonneg (⟪m, d⟫ - ‖d‖ ^ 2)]

variable [IsProbabilityMeasure P]

theorem mixed (h : DiscountedSteps P F n D K) (hk : n ≤ k) :
    let m := discountedPartial n D k
    Integrable (fun y => ‖m y‖ ^ 2 * ‖D k y‖ ^ 2) P ∧
    ∀ᵐ x ∂P, P[fun y => ‖m y‖ ^ 2 * ‖D k y‖ ^ 2 | F n] x ≤
      K / ((k : ℝ) + 1) ^ 2 * P[fun y => ‖m y‖ ^ 2 | F n] x := by
  let m := discountedPartial n D k
  let v := K / ((k : ℝ) + 1) ^ 2
  let f := fun y => ‖m y‖ ^ 2
  let g := fun y => ‖D k y‖ ^ 2
  have hf : Integrable f P := (h.partial_memLp k 2).norm.integrable_sq
  have hg : Integrable g P := (h.memLp k hk).norm.integrable_sq
  have hi : Integrable (f * g) P :=
    (square_top (h.partial_memLp k ∞)).integrable_mul (memLp_one_iff_integrable.mpr hg)
  have hm : StronglyMeasurable[F k] f := (h.partial_adapted k).norm.pow 2
  have ha : P[f * g | F k] ≤ᵐ[P] fun y => v * f y := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hm hi hg,
      h.variance k hk] with x hx hv
    change P[f * g | F k] x = f x * P[g | F k] x at hx
    rw [hx, mul_comm v]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  refine ⟨hi, ?_⟩
  filter_upwards [tower_le hk (hf.const_mul v) ha,
    condExp_mul_const_left (P := P) v f (F n)] with x hx he using hx.trans_eq he

variable [CompleteSpace E]

theorem second_succ (h : DiscountedSteps P F n D K) (hk : n ≤ k) :
    ∀ᵐ x ∂P, P[fun y => ‖discountedPartial n D (k + 1) y‖ ^ 2 | F n] x =
      P[fun y => ‖discountedPartial n D k y‖ ^ 2 | F n] x +
      P[fun y => ‖D k y‖ ^ 2 | F n] x := by
  let m := discountedPartial n D k
  let f := fun y => ‖m y‖ ^ 2
  let g := fun y => ⟪(2 : ℝ) • m y, D k y⟫
  let u := fun y => ‖D k y‖ ^ 2
  have hf : Integrable f P := (h.partial_memLp k 2).norm.integrable_sq
  have hu : Integrable u P := (h.memLp k hk).norm.integrable_sq
  have hm : StronglyMeasurable[F k] ((2 : ℝ) • m) :=
    stronglyMeasurable_const.smul (h.partial_adapted k)
  obtain ⟨hg, hz⟩ := orthogonal h hk hm ((h.partial_memLp k 2).const_smul (2 : ℝ))
  have he : (fun y => ‖discountedPartial n D (k + 1) y‖ ^ 2) = f + g + u := by
    funext y
    rw [discountedPartial_succ hk, Pi.add_apply, norm_add_sq_real,
      Pi.add_apply, Pi.add_apply]
    unfold g
    rw [real_inner_smul_left]
  rw [he]
  filter_upwards [condExp_add (hf.add hg) hu (F n), condExp_add hf hg (F n), hz]
    with x h1 h2 h3
  change P[f + g + u | F n] x = P[f + g | F n] x + P[u | F n] x at h1
  change P[f + g | F n] x = P[f | F n] x + P[g | F n] x at h2
  change P[g | F n] x = 0 at h3
  rw [h1, h2, h3, add_zero]

/-- Conditional fourth moment recurrence at the initial date. -/
theorem fourth_succ (h : DiscountedSteps P F n D K) (hk : n ≤ k) :
    ∀ᵐ x ∂P, P[fun y => ‖discountedPartial n D (k + 1) y‖ ^ 4 | F n] x ≤
      P[fun y => ‖discountedPartial n D k y‖ ^ 4 | F n] x +
      8 * (K / ((k : ℝ) + 1) ^ 2 * P[fun y => ‖discountedPartial n D k y‖ ^ 2 | F n] x) +
      3 * (K ^ 2 / ((k : ℝ) + 1) ^ 3) := by
  let m := discountedPartial n D k
  let Z := fun y => (4 * ‖m y‖ ^ 2) • m y
  let f := fun y => ‖m y‖ ^ 4
  let g := fun y => ⟪Z y, D k y⟫
  let u := fun y => ‖m y‖ ^ 2 * ‖D k y‖ ^ 2
  let w := fun y => ‖D k y‖ ^ 4
  let t := fun y => ‖discountedPartial n D (k + 1) y‖ ^ 4
  have hm : StronglyMeasurable[F k] m := h.partial_adapted k
  have hZ : StronglyMeasurable[F k] Z :=
    (stronglyMeasurable_const.mul (hm.norm.pow 2)).smul hm
  have hZ2 : MemLp Z 2 P :=
    ((square_top (h.partial_memLp k ∞)).const_mul 4).smul (h.partial_memLp k 2)
  have hf : Integrable f P := (h.partial_memLp k (↑(4 : ℕ))).integrable_norm_pow (by decide)
  have hw : Integrable w P := (h.step_memLp hk (↑(4 : ℕ))).integrable_norm_pow (by decide)
  have ht : Integrable t P :=
    (h.partial_memLp (k + 1) (↑(4 : ℕ))).integrable_norm_pow (by decide)
  obtain ⟨hg, hz⟩ := orthogonal h hk hZ hZ2
  obtain ⟨hu, hub⟩ := mixed h hk
  have hwb := tower_bound (F := F) (P := P) (f := w) hk (h.step_fourth hk)
  have hle : t ≤ᵐ[P] f + g + (8 : ℝ) • u + (3 : ℝ) • w := by
    refine .of_forall fun y => ?_
    unfold t
    rw [discountedPartial_succ hk]
    exact norm_add_fourth (m y) (D k y)
  have ha := condExp_mono (m := F n) ht
    (((hf.add hg).add (hu.smul (8 : ℝ))).add (hw.smul (3 : ℝ))) hle
  filter_upwards [ha, condExp_add ((hf.add hg).add (hu.smul (8 : ℝ)))
      (hw.smul (3 : ℝ)) (F n), condExp_add (hf.add hg) (hu.smul (8 : ℝ)) (F n),
      condExp_add hf hg (F n), hz, condExp_smul (μ := P) (8 : ℝ) u (F n),
      condExp_smul (μ := P) (3 : ℝ) w (F n), hub, hwb] with x hx h1 h2 h3 h0 h8 h4 hU hW
  change P[t | F n] x ≤ _
  refine hx.trans ?_
  change P[f + g + (8 : ℝ) • u + (3 : ℝ) • w | F n] x =
    P[f + g + (8 : ℝ) • u | F n] x + P[(3 : ℝ) • w | F n] x at h1
  change P[f + g + (8 : ℝ) • u | F n] x =
    P[f + g | F n] x + P[(8 : ℝ) • u | F n] x at h2
  change P[f + g | F n] x = P[f | F n] x + P[g | F n] x at h3
  change P[g | F n] x = 0 at h0
  rw [h1, h2, h3, h0, add_zero, h8, h4, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (by norm_num)))
    (mul_le_mul_of_nonneg_left hW (by norm_num))

end MomentProof

end CQL.TransverseEscape
