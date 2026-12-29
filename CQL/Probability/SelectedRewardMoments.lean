module

public import CQL.Probability.ObservedInformation
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Conditional moments of the implemented alternative

Appendix A, (A.5), lines 217–227, PDF p. 49. The finite sum below selects the implemented
alternative while conditioning on information revealed before its potential reward is observed.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal

namespace CQL.Probability

variable {Ω A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S}
variable {P : Measure Ω} [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

omit [MeasurableSpace A] mΩ in
private theorem selected_as_sum (a : Ω → A) (Z : A → Ω → ℝ) :
    (fun x => Z (a x) x) = ∑ i : A, {x | a x = i}.indicator (Z i) := by
  funext x
  simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  exact (Finset.sum_ite_eq_of_mem Finset.univ (a x) (fun i => Z i x) (Finset.mem_univ _)).symm

/-- An integrable reward statistic at the selected arm has conditional expectation
equal to its primitive integral at that arm. Finite data-dependent selection is allowed. -/
theorem ObjectiveSampling.selectedRewardTest (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ)
    (f : ℝ → ℝ) (hf : Measurable f) (hInt : ∀ a, Integrable f (R.law a)) :
    Integrable (fun x => f (reward X k x)) P ∧
      P[fun x => f (reward X k x) | beforeReward X k] =ᵐ[P]
        fun x => ∫ t, f t ∂R.law (X.arm k x) := by
  let := h.armDiscrete
  have hH := h.beforeReward_le k
  have ha := armKnown X k
  let Z (i : A) := f ∘ X.potential k i
  let B (i : A) := {x | X.arm k x = i}
  have hB (i) : MeasurableSet[beforeReward X k] (B i) := ha (measurableSet_singleton i)
  have hZ (i) : Integrable (Z i) P := (h.potentialLaw k i).integrable_comp (hInt i)
  have hBI (i) : Integrable ((B i).indicator (Z i)) P := (hZ i).indicator (hH _ (hB i))
  have hsel : (fun x => f (reward X k x)) = ∑ i, (B i).indicator (Z i) := selected_as_sum (X.arm k) Z
  rw [hsel]
  refine ⟨integrable_finsetSum' _ fun i _ => hBI i, ?_⟩
  have hcond (i) : P[Z i | beforeReward X k] =ᵐ[P] (fun _ => ∫ t, f t ∂R.law i) := by
    have htest : Measurable[information (X.potential k i)] (Z i) := hf.comp (comap_measurable _)
    refine (condExp_indep_eq (h.potentialMeasurable k i).comap_le hH htest.stronglyMeasurable
      (h.freshReward k i)).trans ?_
    exact .of_forall fun _ => (h.potentialLaw k i).integral_comp hf.aestronglyMeasurable
  have hpiece (i) : P[(B i).indicator (Z i) | beforeReward X k] =ᵐ[P]
      (B i).indicator (fun _ => ∫ t, f t ∂R.law i) := by
    refine (condExp_indicator (hZ i) (hB i)).trans ?_
    filter_upwards [hcond i] with x hx
    by_cases hxB : x ∈ B i <;> simp [hxB, hx]
  filter_upwards [condExp_finsetSum (s := Finset.univ) (fun i _ => hBI i) (beforeReward X k),
    ae_all_iff.2 hpiece] with x hx he
  rw [hx, Finset.sum_apply]
  simp_rw [he]
  change ∑ i, {x | X.arm k x = i}.indicator (fun _ => ∫ t, f t ∂R.law i) x = _
  simp [Set.indicator]

/-- The two conditional moment assertions in (A.5), including square integrability
of the selected reward and the original uniform constant. -/
theorem ObjectiveSampling.selectedRewardMoments {M₂ : ℝ} (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (k : ℕ) :
    Integrable (fun x => reward X k x ^ 2) P ∧
      (P[reward X k | beforeReward X k] =ᵐ[P] (fun x => D.mean (X.arm k x))) ∧
      ∀ᵐ x ∂P, P[fun y => reward X k y ^ 2 | beforeReward X k] x ≤ M₂ := by
  obtain ⟨_, hmean⟩ := h.selectedRewardTest k id measurable_id (hm.integrable D R)
  obtain ⟨hsq, he⟩ := h.selectedRewardTest k (fun y => y ^ 2) (measurable_id.pow_const 2)
    hm.squareIntegrable
  refine ⟨hsq, hmean.trans (.of_forall fun x => hm.mean (X.arm k x)), ?_⟩
  filter_upwards [he] with x hx
  exact hx.trans_le (hm.secondMoment (X.arm k x))

end CQL.Probability
