module

public import CQL.TransverseEscape.MomentData
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional moments after translation by the initial transverse coordinate

December 24, Appendix A, physical p. 59, lines 2651–2653. The starting
coordinate can be set to zero outside the initial neighborhood. Its bound is
used for integrability only and does not enter the constants.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace CQL.TransverseEscape

/-- Uniform coefficient in the conditional fourth moment of the translated sum. -/
def smallBallFourth (K : ℝ) : ℝ := 8 * (1 + 11 * K ^ 2)

theorem smallBallFourth_pos (K : ℝ) : 0 < smallBallFourth K := by
  unfold smallBallFourth
  positivity

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℕ mΩ}
    {n : ℕ} {D : ℕ → Ω → E} {K H c : ℝ} {M Y : Ω → E} {G : Set Ω}

/-- Integrability of the fourth power for an almost everywhere defined limit. -/
theorem smallBall_integrable_fourth {Z : Ω → E} (hZ : MemLp Z 4 P) :
    Integrable (fun x => ‖Z x‖ ^ 4) P := by
  apply MemLp.integrable_norm_pow'
  simpa using hZ

section Inner

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The conditional cross term vanishes by centering, even for random initial data. -/
theorem DiscountedLimit.shifted_second_eq (h : DiscountedLimit P F n D K M)
    (hY : StronglyMeasurable[F n] Y) (hB : ∀ᵐ x ∂P, ‖Y x‖ ≤ H) :
    ∀ᵐ x ∂P, P[fun y => ‖Y y + M y‖ ^ 2 | F n] x =
      ‖Y x‖ ^ 2 + P[fun y => ‖M y‖ ^ 2 | F n] x := by
  have hY₂ : MemLp Y 2 P := MemLp.of_bound (hY.mono (F.le n)).aestronglyMeasurable _ hB
  let U := fun x => ‖Y x‖ ^ 2
  let V := fun x => ‖M x‖ ^ 2
  let W := fun x => ⟪Y x, M x⟫
  have hU : Integrable U P := hY₂.norm.integrable_sq
  have hV : Integrable V P := h.memLp_two.norm.integrable_sq
  have hW : Integrable W P := by
    refine (hY₂.norm.integrable_mul h.memLp_two.norm).mono'
      (hY₂.aestronglyMeasurable.inner h.memLp_two.aestronglyMeasurable) ?_
    exact .of_forall fun _ => norm_inner_le_norm _ _
  have hUeq : P[U | F n] = U :=
    condExp_of_stronglyMeasurable (F.le n) (hY.norm.pow 2) hU
  have hWeq : P[W | F n] =ᵐ[P] 0 := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
      hY hW (h.memLp_two.integrable one_le_two), h.center] with x hx hz
    change P[W | F n] x = ⟪Y x, P[M | F n] x⟫ at hx
    change P[M | F n] x = 0 at hz
    rw [hx, hz, inner_zero_right]
    rfl
  have hexp : (fun y => ‖Y y + M y‖ ^ 2) = U + (2 : ℝ) • W + V := by
    funext y
    exact norm_add_sq_real _ _
  rw [hexp]
  filter_upwards [condExp_add (hU.add (hW.smul (2 : ℝ))) hV (F n),
    condExp_add hU (hW.smul (2 : ℝ)) (F n), condExp_smul (μ := P) (2 : ℝ) W (F n),
    hWeq] with x h₁ h₂ h₃ h₄
  rw [h₁, Pi.add_apply, h₂, Pi.add_apply, hUeq, h₃, Pi.smul_apply, h₄, Pi.zero_apply,
    smul_zero, add_zero]

/-- The lower estimate is needed only on the histories with a variance lower bound. -/
theorem DiscountedLimit.shifted_second (h : DiscountedLimit P F n D K M)
    (hY : StronglyMeasurable[F n] Y) (hB : ∀ᵐ x ∂P, ‖Y x‖ ≤ H)
    (hLow : ∀ᵐ x ∂P, x ∈ G → c / (n : ℝ) ≤ P[fun y => ‖M y‖ ^ 2 | F n] x) :
    ∀ᵐ x ∂P, x ∈ G → ‖Y x‖ ^ 2 + c / (n : ℝ) ≤
      P[fun y => ‖Y y + M y‖ ^ 2 | F n] x := by
  filter_upwards [h.shifted_second_eq hY hB, hLow] with x he hl hx
  rw [he]
  exact add_le_add_right (hl hx) _

end Inner

/-- The fourth moment upper bound holds on all histories. -/
theorem DiscountedLimit.shifted_fourth [NormedSpace ℝ E] (h : DiscountedLimit P F n D K M)
    (hY : StronglyMeasurable[F n] Y) (hB : ∀ᵐ x ∂P, ‖Y x‖ ≤ H) :
    ∀ᵐ x ∂P, P[fun y => ‖Y y + M y‖ ^ 4 | F n] x ≤
      smallBallFourth K * (‖Y x‖ ^ 4 + 1 / (n : ℝ) ^ 2) := by
  have hY₄ : MemLp Y 4 P := MemLp.of_bound (hY.mono (F.le n)).aestronglyMeasurable _ hB
  let U := fun x => ‖Y x‖ ^ 4
  let V := fun x => ‖M x‖ ^ 4
  have hU : Integrable U P := smallBall_integrable_fourth hY₄
  have hV : Integrable V P := smallBall_integrable_fourth h.memLp_four
  have hUeq : P[U | F n] = U :=
    condExp_of_stronglyMeasurable (F.le n) (hY.norm.pow 4) hU
  have hm : (fun x => ‖Y x + M x‖ ^ 4) ≤ᵐ[P] (8 : ℝ) • (U + V) := by
    refine .of_forall fun x => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans ?_
    change (‖Y x‖ + ‖M x‖) ^ 4 ≤ 8 * (‖Y x‖ ^ 4 + ‖M x‖ ^ 4)
    have hp := add_pow_le (norm_nonneg (Y x)) (norm_nonneg (M x)) 4
    norm_num at hp
    exact hp
  have hZ : Integrable (fun x => ‖Y x + M x‖ ^ 4) P :=
    smallBall_integrable_fourth (hY₄.add h.memLp_four)
  filter_upwards [condExp_mono (m := F n) hZ ((hU.add hV).smul (8 : ℝ)) hm,
    condExp_smul (μ := P) (8 : ℝ) (U + V) (F n), condExp_add hU hV (F n),
    h.fourth] with x hx he ha hf
  refine hx.trans ?_
  rw [he, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply, hUeq]
  change 8 * (‖Y x‖ ^ 4 + P[fun y => ‖M y‖ ^ 4 | F n] x) ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hf _) (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
  unfold smallBallFourth
  rw [div_eq_mul_inv, one_div]
  linarith only [show 0 ≤ K ^ 2 * ‖Y x‖ ^ 4 by positivity,
    show 0 ≤ ((n : ℝ) ^ 2)⁻¹ by positivity]

end CQL.TransverseEscape
