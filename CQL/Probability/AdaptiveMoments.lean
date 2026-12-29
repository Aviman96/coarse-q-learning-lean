module

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Martingale.Basic

/-!
# Conditional moments before and after a choice

Appendix A, lines 217–249, PDF p. 49. A bounded factor revealed before the reward
may select a class and use its previous visit count. The reward itself may be unbounded.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory

namespace CQL.Probability

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]

/-- The pre-menu filtration and intermediate pre-reward information used in Lemma A.3.
The random center is the conditional reward mean at the larger sigma algebra. -/
structure AdaptiveMoments (P : Measure Ω) (F : Filtration ℕ mΩ) (G : ℕ → MeasurableSpace Ω)
    (choose : ℕ → Ω → S) (r m : ℕ → Ω → ℝ) (M₂ : ℝ) : Prop where
  classFinite : Finite S
  classDiscrete : MeasurableSingletonClass S
  before : ∀ k, F k ≤ G k
  after : ∀ k, G k ≤ F (k + 1)
  choiceKnown : ∀ k, Measurable[G k] (choose k)
  centerKnown : ∀ k, Measurable[G k] (m k)
  rewardKnownNext : ∀ k, Measurable[F (k + 1)] (r k)
  squareIntegrable : ∀ k, Integrable (fun x => r k x ^ 2) P
  conditionalMean : ∀ k, P[r k | G k] =ᵐ[P] m k
  conditionalSecondMoment : ∀ k, ∀ᵐ x ∂P, P[fun y => r k y ^ 2 | G k] x ≤ M₂

variable {P : Measure Ω} [IsProbabilityMeasure P] {H : MeasurableSpace Ω}
variable {r m w : Ω → ℝ} {M₂ : ℝ}

/-- The conditional variance bound after multiplication by a known bounded factor.
The factor may be correlated with the random conditional mean. -/
theorem boundedWeight_conditionalMoments (hH : H ≤ mΩ) (hr : MemLp r 2 P)
    (hm : Measurable[H] m) (hmean : P[r | H] =ᵐ[P] m)
    (hsecond : ∀ᵐ x ∂P, P[fun y => r y ^ 2 | H] x ≤ M₂)
    (hw : Measurable[H] w) (hbound : MemLp w ⊤ P) :
    MemLp (w * (r - m)) 2 P ∧ (P[w * (r - m) | H] =ᵐ[P] 0) ∧
      ∀ᵐ x ∂P, P[(w * (r - m)) ^ 2 | H] x ≤ w x ^ 2 * M₂ := by
  have hmL : MemLp m 2 P := (hr.condExp one_le_two).ae_eq hmean
  have hdiff := hr.sub hmL
  have hprod : MemLp (w * (r - m)) 2 P := hbound.mul hdiff
  refine ⟨hprod, ?_, ?_⟩
  · have hsub := condExp_sub (m := H) (hr.integrable one_le_two) (hmL.integrable one_le_two)
    rw [condExp_of_stronglyMeasurable hH hm.stronglyMeasurable (hmL.integrable one_le_two)] at hsub
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable
      (hprod.integrable one_le_two) (hdiff.integrable one_le_two), hsub, hmean] with x hp hs he
    change P[w * (r - m) | H] x = w x * (P[r - m | H] x) at hp
    change P[r - m | H] x = P[r | H] x - m x at hs
    simp [hp, hs, he]
  · have hvar : P[(r - m) ^ 2 | H] =ᵐ[P] Var[r; P | H] := by
      apply condExp_congr_ae
      filter_upwards [hmean] with x hx
      change (r x - m x) ^ 2 = (r x - P[r | H] x) ^ 2
      rw [hx]
    have hprod' : Integrable (w ^ 2 * (r - m) ^ 2) P := by
      rw [← mul_pow]
      exact hprod.integrable_sq
    rw [mul_pow]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hw.stronglyMeasurable.pow 2)
      hprod' hdiff.integrable_sq, hvar, condVar_ae_le_condExp_sq hH hr, hsecond] with x hp hv hb hs
    change P[w ^ 2 * (r - m) ^ 2 | H] x = w x ^ 2 * P[(r - m) ^ 2 | H] x at hp
    rw [hp, hv]
    exact mul_le_mul_of_nonneg_left (hb.trans hs) (sq_nonneg _)

/-- Conditioning a centered increment a second time at the smaller filtration. -/
theorem condExp_zero_of_condExp_zero {K : MeasurableSpace Ω} {f : Ω → ℝ}
    (hKH : K ≤ H) (hH : H ≤ mΩ) (h : P[f | H] =ᵐ[P] 0) : P[f | K] =ᵐ[P] 0 := by
  calc
    P[f | K] =ᵐ[P] P[P[f | H] | K] := (condExp_condExp_of_le hKH hH).symm
    _ =ᵐ[P] P[0 | K] := condExp_congr_ae h
    _ = 0 := condExp_zero

end CQL.Probability
