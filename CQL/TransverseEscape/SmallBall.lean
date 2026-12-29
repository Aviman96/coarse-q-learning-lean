module

public import CQL.TransverseEscape.SmallBallTest
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Uniform conditional escape probability

December 24, Appendix A, physical p. 59, lines 2651–2662. The constants
below depend only on the variance lower bound and the moment coefficient.
The exit estimate is on the histories where the lower variance estimate
holds. The complementary case of large early exit probability is separate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace CQL.TransverseEscape

/-- The factor in the radius at scale `1 / √n`. -/
def smallBallRadius (c : ℝ) : ℝ := Real.sqrt (c / 2)

/-- A positive conditional probability of attaining the prescribed radius. -/
def smallBallMass (c K : ℝ) : ℝ := (min 1 c) ^ 2 / (4 * smallBallFourth K)

theorem smallBallRadius_pos {c : ℝ} (hc : 0 < c) : 0 < smallBallRadius c :=
  Real.sqrt_pos.mpr (half_pos hc)

theorem smallBallMass_pos {c : ℝ} (hc : 0 < c) (K : ℝ) : 0 < smallBallMass c K := by
  have hK := smallBallFourth_pos K
  unfold smallBallMass
  positivity

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℕ mΩ}
    {n : ℕ} {D : ℕ → Ω → E} {K H c : ℝ} {M Y : Ω → E} {G A : Set Ω} {T : Ω → ℝ}

/-- Markov's inequality localized to an initial history event. The error need
only dominate the terminal norm on paths in this event that never exit. -/
theorem smallBall_markov {Z : Ω → E} {a δ : ℝ} (ha : 0 < a)
    (hZ : AEStronglyMeasurable Z P)
    (hS : ∀ᵐ x ∂P, x ∈ G → δ ≤
      P[({y | a ≤ ‖Z y‖}.indicator (fun _ => (1 : ℝ))) | F n] x)
    (hG : MeasurableSet[F n] G) (hA : MeasurableSet A)
    (hT : Integrable T P) (h0 : ∀ᵐ x ∂P, 0 ≤ T x)
    (hErr : ∀ᵐ x ∂P, x ∈ G → P[T | F n] x ≤ a * δ / 2)
    (hNo : ∀ᵐ x ∂P, x ∈ G → x ∉ A → ‖Z x‖ ≤ T x) :
    ∀ᵐ x ∂P, x ∈ G → δ / 2 ≤ P[A.indicator (fun _ => (1 : ℝ)) | F n] x := by
  let S := {y | a ≤ ‖Z y‖}
  let I := S.indicator (fun _ => (1 : ℝ))
  let J := A.indicator (fun _ => (1 : ℝ))
  have hi : Integrable I P := (integrable_const (1 : ℝ)).indicator₀
    (aestronglyMeasurable_const.nullMeasurableSet_le hZ.norm)
  have hj : Integrable J P := (integrable_const (1 : ℝ)).indicator hA
  have hp : G.indicator (a • I) ≤ᵐ[P] G.indicator (a • J + T) := by
    filter_upwards [h0, hNo] with x hx he
    by_cases hg : x ∈ G
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg]
      change a * S.indicator (fun _ => (1 : ℝ)) x ≤
        a * A.indicator (fun _ => (1 : ℝ)) x + T x
      by_cases hs : x ∈ S <;> by_cases he' : x ∈ A
      · simp [Set.indicator_of_mem hs, Set.indicator_of_mem he', hx]
      · rw [Set.indicator_of_mem hs, Set.indicator_of_notMem he', mul_one, mul_zero, zero_add]
        exact le_trans hs (he hg he')
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_mem he', mul_zero, mul_one]
        exact add_nonneg ha.le hx
      · simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem he', hx]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg]
  have hg := F.le n _ hG
  have hmono := condExp_mono (m := F n) ((hi.smul a).indicator hg)
    (((hj.smul a).add hT).indicator hg) hp
  filter_upwards [hmono, condExp_indicator (hi.smul a) hG,
    condExp_indicator ((hj.smul a).add hT) hG, condExp_add (hj.smul a) hT (F n),
    condExp_smul (μ := P) a I (F n), condExp_smul (μ := P) a J (F n),
    hS, hErr] with x hx h₁ h₂ h₃ h₄ h₅ hs he hmem
  rw [h₁, h₂, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
    h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hx
  have hδ : a * δ ≤ a * P[I | F n] x := mul_le_mul_of_nonneg_left (hs hmem) ha.le
  change δ / 2 ≤ P[J | F n] x
  apply (mul_le_mul_iff_right₀ ha).mp
  linarith only [hx, hδ, he hmem]

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On the histories with the lower moment estimate, the translated martingale
attains a fixed multiple of `1 / √n` with uniformly positive probability. -/
theorem DiscountedLimit.smallBall (h : DiscountedLimit P F n D K M)
    (hn : 1 ≤ n) (hc : 0 < c)
    (hY : StronglyMeasurable[F n] Y) (hB : ∀ᵐ x ∂P, ‖Y x‖ ≤ H)
    (hLow : ∀ᵐ x ∂P, x ∈ G → c / (n : ℝ) ≤ P[fun y => ‖M y‖ ^ 2 | F n] x) :
    ∀ᵐ x ∂P, x ∈ G → smallBallMass c K ≤
      P[({y | smallBallRadius c / Real.sqrt n ≤ ‖Y y + M y‖}.indicator
        (fun _ => (1 : ℝ))) | F n] x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hY₂ : MemLp Y 2 P := MemLp.of_bound (hY.mono (F.le n)).aestronglyMeasurable _ hB
  have hY₄ : MemLp Y 4 P := MemLp.of_bound (hY.mono (F.le n)).aestronglyMeasurable _ hB
  have ht := smallBall_conditional_test (F.le n) (hY₂.add h.memLp_two) (hY₄.add h.memLp_four)
    (smallBallRadius c / Real.sqrt n)
  filter_upwards [ht, h.shifted_second hY hB hLow, h.shifted_fourth hY hB]
    with x htest hu hw hx
  have hd : 0 < min 1 c := lt_min one_pos hc
  refine smallBall_optimization hd (smallBallFourth_pos K)
    (show 0 < ‖Y x‖ ^ 2 + 1 / (n : ℝ) by positivity) ?_ ?_ htest
  · rw [div_pow, smallBallRadius, Real.sq_sqrt (half_pos hc).le, Real.sq_sqrt hn'.le]
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) c) (sq_nonneg ‖Y x‖)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) c) (inv_nonneg.mpr hn'.le)
    have h₃ := hu hx
    simp only [Pi.add_apply, div_eq_mul_inv] at h₃ ⊢
    linarith only [h₁, h₂, h₃, sq_nonneg ‖Y x‖]
  · refine hw.trans (mul_le_mul_of_nonneg_left ?_ (smallBallFourth_pos K).le)
    rw [one_div, one_div, ← inv_pow]
    linarith only [mul_nonneg (sq_nonneg ‖Y x‖) (inv_nonneg.mpr hn'.le)]

/-- The small-ball estimate and the conditional error bound force exit on
the histories with the lower moment estimate. -/
theorem DiscountedLimit.smallBall_exit (h : DiscountedLimit P F n D K M)
    (hn : 1 ≤ n) (hc : 0 < c)
    (hY : StronglyMeasurable[F n] Y) (hB : ∀ᵐ x ∂P, ‖Y x‖ ≤ H)
    (hLow : ∀ᵐ x ∂P, x ∈ G → c / (n : ℝ) ≤ P[fun y => ‖M y‖ ^ 2 | F n] x)
    (hG : MeasurableSet[F n] G) (hA : MeasurableSet A)
    (hT : Integrable T P) (h0 : ∀ᵐ x ∂P, 0 ≤ T x)
    (hErr : ∀ᵐ x ∂P, x ∈ G → P[T | F n] x ≤
      smallBallRadius c * smallBallMass c K / (2 * Real.sqrt n))
    (hNo : ∀ᵐ x ∂P, x ∈ G → x ∉ A → ‖Y x + M x‖ ≤ T x) :
    ∀ᵐ x ∂P, x ∈ G → smallBallMass c K / 2 ≤
      P[A.indicator (fun _ => (1 : ℝ)) | F n] x := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  refine smallBall_markov (div_pos (smallBallRadius_pos hc) (Real.sqrt_pos.mpr hn'))
    ((hY.mono (F.le n)).aestronglyMeasurable.add h.memLp_two.aestronglyMeasurable)
    (h.smallBall hn hc hY hB hLow) hG hA hT h0 ?_ hNo
  filter_upwards [hErr] with x hx hg
  refine (hx hg).trans_eq ?_
  ring

end CQL.TransverseEscape
