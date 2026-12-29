module

public import CQL.Probability.EscapeExcitationLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith

/-!
# An incidence lower bound for the absolute jump

Condition on the full history. The center is measurable there, while
the observed incidence and realized reward belong to the next period.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace CQL.Probability

/-- A signed contribution from any one event controls a conditional
absolute moment. Integrability of the center restricted to this event
follows by subtraction. -/
theorem incidence_abs_le_condExp {Ω : Type*} {F : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) {J G c q : Ω → ℝ} {a : ℝ}
    (hJ : Integrable J P) (hG : Integrable G P)
    (hc : Measurable[F] c) (hJG : ∀ x ∈ A, J x = G x - c x)
    (hI : P[A.indicator (fun _ => (1:ℝ)) | F] =ᵐ[P] q)
    (hM : P[A.indicator G | F] =ᵐ[P] fun x => q x * a) :
    ∀ᵐ x ∂P, q x * |a - c x| ≤ P[fun y => |J y| | F] x := by
  let I := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable I P := (integrable_const _).indicator hA
  have he : c * I = A.indicator G - A.indicator J := by
    funext x
    by_cases hx : x ∈ A <;> simp [I, hx, hJG]
  have hiJ := hJ.indicator hA
  have hiG := hG.indicator hA
  have hci : Integrable (c * I) P := he.symm ▸ hiG.sub hiJ
  have hp := condExp_mul_of_stronglyMeasurable_left hc.stronglyMeasurable hci hi
  rw [he] at hp
  have hl : |A.indicator J| ≤ᵐ[P] |J| := by
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ A <;> simp [hx]
  have ha := (abs_condExp_ae_le_condExp_abs (μ := P) (m := F) (A.indicator J)).trans
    (condExp_mono hiJ.abs hJ.abs hl)
  filter_upwards [hI, hM, hp, condExp_sub (m := F) hiG hiJ, ha] with x hi' hm' hp' hs' ha'
  change P[A.indicator G - A.indicator J | F] x = c x * P[I | F] x at hp'
  change P[A.indicator G - A.indicator J | F] x =
    P[A.indicator G | F] x - P[A.indicator J | F] x at hs'
  rw [hi'] at hp'
  rw [hm', hp'] at hs'
  have he' : P[A.indicator J | F] x = q x * (a - c x) := by
    linarith only [hs']
  change |P[A.indicator J | F] x| ≤ _ at ha'
  rw [he', abs_mul] at ha'
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans ha'

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- The event may pool multiple physical menus and representatives.
Only the reduced mean appears in its signed contribution. -/
theorem ObjectiveSampling.incidence_abs_lower (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (k : ℕ) {w : Finset S} {s : S}
    (hw : 0 < rawMenuMass D w) (hs : s ∈ w)
    {J c : Ω → ℝ} (hJ : Integrable J P) (hc : Measurable[beforeMenu X k] c)
    (u v : ℝ) (he : ∀ x, (observed D X k x).1 = w → X.choice k x = s →
      J x = u + v * reward X k x - c x) :
    ∀ᵐ x ∂P, rawMenuMass D w * logit β (pathValue X κ v₀ k x) w s *
      |u + v * rawMean D w s - c x| ≤ P[fun y => |J y| | beforeMenu X k] x := by
  let := h.classDiscrete
  let := mixture_probability D R hw hs
  let A₀ := observed D X k ⁻¹' incidenceCell w s
  let g (r : ℝ) := u + v*r
  have hr : Integrable (reward X k) P :=
    ((memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).mpr
      (h.selectedRewardMoments hm k).1).integrable one_le_two
  have hi : Integrable (g ∘ reward X k) P := (integrable_const u).add (hr.const_mul v)
  have he' : ∀ x ∈ A₀, J x = (g ∘ reward X k) x - c x := fun x hx => he x hx.1 hx.2.1
  have hI := h.incidence_condExp k w s (g := fun _ => (1:ℝ)) measurable_const
    (integrable_const 1)
  have hM := h.incidence_condExp k w s (g := g)
    (measurable_const.add (measurable_const.mul measurable_id)) hi
  have hR : Integrable (fun r : ℝ => r) (mixture D R w s) :=
    integrable_mixture D R (hm.integrable D R) _ _
  have hg : (∫ r, g r ∂mixture D R w s) = u + v * rawMean D w s := by
    unfold g
    rw [integral_add (integrable_const _) (hR.const_mul _), integral_const,
      integral_const_mul, integral_mixture_id D R hm]
    simp
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hI
  simp only [hg] at hM
  exact incidence_abs_le_condExp (F := beforeMenu X k) (P := P)
    (q := fun x => rawMenuMass D w * logit β (pathValue X κ v₀ k x) w s)
    (a := u + v * rawMean D w s)
    (h.observedMeasurable k (measurableSet_incidenceCell w s)) hJ hi hc he' hI hM

end CQL.Probability
