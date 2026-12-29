module

public import CQL.Probability.StepLaw

/-!
# Conditional expectations from a finite family of reward laws

For a finite known label, each history-event restriction of the selected
reward has a scaled primitive measure as its pushforward. Integrating that
identity permits arbitrary integrable (including signed) statistics.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.Probability

variable {Ω E I : Type*} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
variable {P : Measure Ω} {Y : Ω → E} {J : Ω → I} {ν : I → Measure E}

private theorem sum_fiber_restrictions (hJ : Measurable J) (H : Set Ω) :
    ∑ i, P.restrict (H ∩ J ⁻¹' {i}) = P.restrict H := by
  simp_rw [inter_comm H, ← Measure.restrict_restrict (hJ (measurableSet_singleton _))]
  ext B hB
  simpa only [sum_apply, Measure.restrict_apply hB] using (measure_partition (P.restrict H) J hJ B).symm

omit [Fintype I] in
theorem HasStepLaw.map_restrict_fiber (h : HasStepLaw P F Y (fun x => ν (J x))) (hF : F ≤ mΩ)
    (hY : Measurable Y) (hJ : Measurable[F] J) {H : Set Ω} (hH : MeasurableSet[F] H) (i : I) :
    (P.restrict (H ∩ J ⁻¹' {i})).map Y = P (H ∩ J ⁻¹' {i}) • ν i := by
  have hU := hH.inter (hJ (measurableSet_singleton i))
  ext B hB
  rw [Measure.map_apply hY hB, Measure.restrict_apply (hY hB), inter_comm,
    (h B hB).2 _ hU, smul_apply, smul_eq_mul]
  calc
    _ = ∫⁻ _ in H ∩ J ⁻¹' {i}, ν i B ∂P :=
      setLIntegral_congr_fun (hF _ hU) fun x hx => by simp [show J x = i from hx.2]
    _ = _ := by rw [setLIntegral_const, mul_comm]

theorem HasStepLaw.finiteConditionalIntegral [IsFiniteMeasure P]
    (h : HasStepLaw P F Y (fun x => ν (J x))) (hF : F ≤ mΩ)
    (hY : Measurable Y) (hJ : Measurable[F] J) (g : E → ℝ) (hg : Measurable g)
    (hint : ∀ i, Integrable g (ν i)) :
    Integrable (fun x => g (Y x)) P ∧
    P[fun x => g (Y x) | F] =ᵐ[P] (fun x => ∫ r, g r ∂ν (J x)) := by
  let m (i : I) := ∫ r, g r ∂ν i
  have hJ₀ := hJ.mono hF le_rfl
  have hGint (H : Set Ω) (hH : MeasurableSet[F] H) (i : I) :
      Integrable (fun x => g (Y x)) (P.restrict (H ∩ J ⁻¹' {i})) := by
    apply (integrable_map_measure hg.stronglyMeasurable.aestronglyMeasurable hY.aemeasurable).mp
    rw [h.map_restrict_fiber hF hY hJ hH i]
    exact (hint i).smul_measure (measure_ne_top _ _)
  have hi : Integrable (fun x => g (Y x)) P := by
    have hp := sum_fiber_restrictions (P := P) hJ₀ univ
    rw [Measure.restrict_univ] at hp
    rw [← hp, integrable_finsetSum_measure]
    exact fun i _ => hGint univ MeasurableSet.univ i
  have hmeas : Measurable[F] (fun x => m (J x)) := (Measurable.of_discrete (f := m)).comp hJ
  have hmi : Integrable (fun x => m (J x)) P := by
    apply Integrable.of_bound (hmeas.mono hF le_rfl).aestronglyMeasurable (∑ i, ‖m i‖)
    exact ae_of_all _ fun x => Finset.single_le_sum (fun i _ => norm_nonneg (m i)) (Finset.mem_univ (J x))
  refine ⟨hi, (ae_eq_condExp_of_forall_setIntegral_eq hF hi (fun _ _ _ => hmi.integrableOn)
    (fun H hH _ => ?_) hmeas.aestronglyMeasurable).symm⟩
  rw [← sum_fiber_restrictions (P := P) hJ₀ H]
  rw [integral_finsetSum_measure (fun _ _ => hmi.integrableOn),
    integral_finsetSum_measure (fun i _ => hGint H hH i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hU := hF _ (hH.inter (hJ (measurableSet_singleton i)))
  calc
    _ = ∫ _ in H ∩ J ⁻¹' {i}, m i ∂P :=
      setIntegral_congr_fun hU fun x hx => by simp [show J x = i from hx.2]
    _ = ∫ r, g r ∂(P.restrict (H ∩ J ⁻¹' {i})).map Y := by
      rw [setIntegral_const, h.map_restrict_fiber hF hY hJ hH i, integral_smul_measure]
      rfl
    _ = _ := integral_map hY.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable

end CQL.Probability
