module

public import CQL.Probability.FrequencyLaw
public import CQL.Probability.ObservedKernels
public import CQL.Probability.SelectedRewardMoments
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Appendix A, (A.10)–(A.11), PDF pp. 50–51. Integrate the actual period
law at the full pre-menu history. The signed class contribution includes the
indicator for the class actually chosen. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.Probability

/-- Integration of a signed statistic against its conditional step law. -/
theorem HasStepLaw.condExp_integral {Ω E : Type*} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → E} {L : Ω → Measure E}
    (h : HasStepLaw P F Y L) (hF : F ≤ mΩ) (hY : Measurable Y)
    (hp : ∀ x, IsProbabilityMeasure (L x)) {g : E → ℝ} (hg : Measurable g)
    (hint : Integrable (g ∘ Y) P) :
    P[g ∘ Y | F] =ᵐ[P] fun x => ∫ y, g y ∂L x := by
  let K : Kernel Ω E := ⟨L, Measure.measurable_measure.mpr fun B hB => ((h B hB).1).mono hF le_rfl⟩
  let J : Kernel[F] Ω E := by
    let _ : MeasurableSpace Ω := F
    exact ⟨L, Measure.measurable_measure.mpr fun B hB => (h B hB).1⟩
  let : IsMarkovKernel K := ⟨hp⟩
  let : IsMarkovKernel J := ⟨hp⟩
  have hmeas : StronglyMeasurable[F] (fun x => ∫ y, g y ∂L x) :=
    hg.stronglyMeasurable.integral_kernel (κ := J)
  have mapEq (H : Set Ω) (hH : MeasurableSet[F] H) :
      (P.restrict H).map Y = (K ∘ₖ Kernel.const Unit (P.restrict H)) () := by
    ext B hB
    rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), inter_comm,
      (h B hB).2 H hH, Kernel.comp_apply' _ _ _ hB, Kernel.const_apply]
    rfl
  have hI (H : Set Ω) (hH : MeasurableSet[F] H) :
      Integrable g ((K ∘ₖ Kernel.const Unit (P.restrict H)) ()) := by
    rw [← mapEq H hH]
    exact (integrable_map_measure hg.aestronglyMeasurable hY.aemeasurable).2 hint.integrableOn
  apply (ae_eq_condExp_of_forall_setIntegral_eq hF hint (fun H hH _ => (hI H hH).integral_comp)
    (fun H hH _ => ?_) hmeas.aestronglyMeasurable).symm
  calc
    _ = ∫ y, g y ∂((K ∘ₖ Kernel.const Unit (P.restrict H)) ()) :=
      (Kernel.integral_comp (hI H hH)).symm
    _ = _ := by rw [← mapEq H hH]; exact integral_map hY.aemeasurable hg.aestronglyMeasurable

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- Class-specific contribution to a calendar period's recorded reward. -/
def indicatedReward (X : Draws Ω A S) (k : ℕ) (s : S) (x : Ω) : ℝ :=
  choiceIndicator X k s x * reward X k x

private def classContribution (s : S) (y : ObjectiveObservation A S) : ℝ :=
  if y.2.1 = s then y.2.2.2 else 0

omit [Fintype A] [Fintype S] in
private theorem measurable_classContribution [MeasurableSingletonClass S] (s : S) :
    Measurable (classContribution (A := A) s) :=
  Measurable.ite (measurable_snd.fst (measurableSet_singleton s)) measurable_snd.snd.snd measurable_const

omit [Fintype A] [Fintype S] [MeasurableSpace A] [MeasurableSpace S] mΩ in
private theorem classContribution_physical (s : S) (k : ℕ) (x : Ω) :
    classContribution s (physical X k x) = indicatedReward X k s x := by
  by_cases he : X.choice k x = s <;> simp [classContribution, physical, indicatedReward, choiceIndicator, visitIndicator, he]

private theorem integral_classContribution [MeasurableSingletonClass S]
    (hm : RewardMoments D R M₂) (v : Valuation S) (s : S) :
    ∫ y, classContribution s y ∂physicalStep D R β v = D.physicalRewardMass β v s := by
  let g := classContribution (A := A) s
  have hg : Measurable g := measurable_classContribution (A := A) s
  have tag (p : PhysicalMenu A) (t : S) (a : A) : Measurable (fun r : ℝ => (p,t,a,r)) := by fun_prop
  have hi (p : PhysicalMenu A) (t : S) (a : A) :
      Integrable g ((R.law a).map fun r => (p,t,a,r)) := by
    rw [integrable_map_measure hg.aestronglyMeasurable (tag p t a).aemeasurable]
    by_cases he : t = s
    · simpa [g, classContribution, Function.comp_def, he] using hm.integrable D R a
    · simp [g, classContribution, Function.comp_def, he]
  have hrow (p : PhysicalMenu A) (t : S) :
      Integrable g (∑ a ∈ representatives D.classOf p t,
        ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) t * D.implementation.weight p t a) •
          (R.law a).map fun r => (p,t,a,r)) :=
    integrable_finsetSum_measure.mpr fun a _ => (hi p t a).smul_measure ENNReal.ofReal_ne_top
  unfold physicalStep ObjectiveModel.physicalRewardMass
  rw [integral_finsetSum_measure (fun p _ => integrable_finsetSum_measure.mpr (fun t _ => hrow p t)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum_measure (fun t _ => hrow p t)]
  have one (t : S) : (∫ y, g y ∂(∑ a ∈ representatives D.classOf p t,
        ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) t * D.implementation.weight p t a) •
          (R.law a).map fun r => (p,t,a,r))) =
      if t = s then D.mass p * logit β v (p.val.image D.classOf) t * physicalMean D.implementation D.mean p t else 0 := by
    rw [integral_finsetSum_measure (fun a _ => (hi p t a).smul_measure ENNReal.ofReal_ne_top)]
    simp_rw [integral_smul_measure,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (D.mass_nonneg p) (logit_nonneg _ _ _ _))
        (D.implementation.nonneg _ _ _)), smul_eq_mul]
    have htag (a : A) := integral_map (μ := R.law a) (tag p t a).aemeasurable hg.aestronglyMeasurable
    simp_rw [htag]
    by_cases he : t = s
    · simp [he, g, classContribution, hm.mean, physicalMean, Finset.mul_sum, mul_assoc]
    · simp [he, g, classContribution]
  simp_rw [one]
  by_cases hs : s ∈ p.val.image D.classOf
  · simp [hs]
  · simp [hs]

theorem ObjectiveSampling.indicatedReward_memLp [IsProbabilityMeasure P]
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) (k : ℕ) (s : S) :
    MemLp (indicatedReward X k s) 2 P := by
  let := h.classDiscrete
  have hr := (memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).2
    (h.selectedRewardMoments hm k).1
  have eqn : indicatedReward X k s = (X.choice k ⁻¹' {s}).indicator (reward X k) := by
    funext x
    by_cases he : X.choice k x = s <;> simp [indicatedReward, choiceIndicator, visitIndicator, Set.indicator, he]
  rw [eqn]
  exact hr.indicator (h.classMeasurable k (measurableSet_singleton s)).nullMeasurableSet

/-- The pre-menu conditional mean of a recorded class contribution on all original labels. -/
theorem ObjectiveSampling.indicatedReward_condExp [IsProbabilityMeasure P]
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) (k : ℕ) (s : S) :
    P[indicatedReward X k s | beforeMenu X k] =ᵐ[P]
      fun x => D.physicalRewardMass β (pathValue X κ v₀ k x) s := by
  let := h.classDiscrete
  let := h.armDiscrete
  have eqn : classContribution (A := A) s ∘ physical X k = indicatedReward X k s :=
    funext (classContribution_physical s k)
  have hi := (h.indicatedReward_memLp hm k s).integrable one_le_two
  rw [← eqn] at hi ⊢
  let V (x : Ω) := valueAtHistory κ v₀ (past (observed D X) k x)
  have hh := (h.physicalStepLaw k).condExp_integral (Y := physical X k)
    (L := fun x => physicalStep D R β (V x)) (h.beforeMenu_le k) (h.physicalMeasurable k)
    (fun x => physicalStep_probability D R β (V x)) (measurable_classContribution s) hi
  apply hh.trans (.of_forall fun x => ?_)
  change (∫ y, classContribution s y ∂physicalStep D R β (V x)) = _
  rw [integral_classContribution hm]
  rw [show V x = _ by exact valueAtHistory_past κ v₀ (observed D X) k x]
  rfl

end CQL.Probability
