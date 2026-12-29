module

public import CQL.Probability.ObservedProcess
public import CQL.Probability.FiniteConditionalIntegral

/-!
# Reward moments conditional on the observed menu and chosen class

Appendix A, lines 143–157 and 217–227 (physical PDF pages 48–49). Alice
knows her class menu and choice. Averaging the alternative reward laws
at this information identifies the reduced payoff and bounds the second
moment under the manuscript's finite second-moment hypothesis.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [DecidableEq S]
variable (D : ObjectiveModel A S) (R : RewardLaws A)

theorem mixture_eq_zero_of_zero_mass {w : Finset S} (hw : rawMenuMass D w = 0) (s : S) :
    mixture D R w s = 0 := by simp [mixture,hw]

theorem mixture_eq_zero_of_notMem {w : Finset S} {s : S} (hs : s ∉ w) :
    mixture D R w s = 0 := by
  unfold mixture
  refine Finset.sum_eq_zero fun p hp => ?_
  have hps : s ∉ p.val.image D.classOf := by simpa [(Finset.mem_filter.mp hp).2] using hs
  have hn : representatives D.classOf p s = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp (mt (representatives_nonempty_iff D.classOf p s).mp hps)
  simp [hn]

variable [Fintype S] [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D R} {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
variable {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

theorem ObjectiveSampling.observedConditionalMoments (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (k : ℕ) :
    let Y := observed D X
    let H := historyInfo Y k ⊔ information (fun x => ((Y k x).1,(Y k x).2.1))
    (P[reward X k | H] =ᵐ[P] fun x => rawMean D (Y k x).1 (Y k x).2.1) ∧
    ∀ᵐ x ∂P, P[fun y => reward X k y ^ 2 | H] x ≤ M₂ := by
  let := h.classDiscrete
  let Y := observed D X
  let J (x : Ω) := ((Y k x).1,(Y k x).2.1)
  let H := historyInfo Y k ⊔ information J
  let _ : MeasurableSpace Ω := mΩ
  have hH : H ≤ mΩ := sup_le (measurable_past h.observedMeasurable k).comap_le
    ((h.observedMeasurable k).fst.prodMk (h.observedMeasurable k).snd.fst).comap_le
  have hJ : Measurable[H] J := (comap_measurable J).mono le_sup_right le_rfl
  have hr := (h.reducedSampling.drawReward k)
  have hmean := (hr.finiteConditionalIntegral (J := J) (ν := fun i => mixture D R i.1 i.2) hH (h.rewardMeasurable k) hJ (fun r => r) measurable_id
    (fun i => integrable_mixture D R (hm.integrable D R) i.1 i.2)).2
  have hsq := (hr.finiteConditionalIntegral (J := J) (ν := fun i => mixture D R i.1 i.2) hH (h.rewardMeasurable k) hJ (fun r => r ^ 2) (by fun_prop)
    (fun i => integrable_mixture D R hm.squareIntegrable i.1 i.2)).2
  constructor
  · change P[reward X k | H] =ᵐ[P] (fun x => ∫ r : ℝ, r ∂mixture D R (J x).1 (J x).2) at hmean
    simp only [integral_mixture_id D R hm] at hmean
    exact hmean
  · filter_upwards [hsq] with x hx
    change P[fun y => reward X k y ^ 2 | H] x = ∫ r, r ^ 2 ∂mixture D R (J x).1 (J x).2 at hx
    change P[fun y => reward X k y ^ 2 | H] x ≤ M₂
    rw [hx]
    have hM : 0 ≤ M₂ := (integral_nonneg (μ := R.law (X.arm k x)) fun r : ℝ => sq_nonneg r).trans
      (hm.secondMoment (X.arm k x))
    rcases (rawMenuMass_nonneg D (J x).1).eq_or_lt with hzero | hpos
    · simpa [mixture_eq_zero_of_zero_mass D R hzero.symm] using hM
    · by_cases hs : (J x).2 ∈ (J x).1
      · exact integral_mixture_sq_le D R hm hpos hs
      · simpa [mixture_eq_zero_of_notMem D R hs] using hM

end CQL.Probability
