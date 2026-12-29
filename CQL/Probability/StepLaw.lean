module

public import CQL.Probability.ObjectiveSampling
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Conditional draws with a finite intermediate observation

The defining set-integral equations can be composed through a finite choice,
including choices of zero conditional probability. No conditional density or
pointwise version on a zero-probability history is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace CQL.Probability

variable {Ω E T I : Type*} {G F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace T]
variable {P : Measure Ω} {Y : Ω → E} {L : Ω → Measure E}

theorem HasStepLaw.map (h : HasStepLaw P F Y L) {f : E → T} (hf : Measurable f) :
    HasStepLaw P F (f ∘ Y) (fun x => (L x).map f) := by
  intro B hB
  simpa only [Measure.map_apply hf hB, Set.preimage_comp] using h _ (hf hB)

theorem HasStepLaw.of_le (h : HasStepLaw P F Y L) (hGF : G ≤ F)
    (hL : ∀ B : Set E, MeasurableSet B → Measurable[G] fun x => L x B) : HasStepLaw P G Y L :=
  fun B hB => ⟨hL B hB, fun H hH => (h B hB).2 H (hGF H hH)⟩

/-- Extend the defining equation from history events to nonnegative,
history-measurable weights, with optional restriction to a history event. -/
theorem HasStepLaw.setLIntegral_event (h : HasStepLaw P F Y L) (hF : F ≤ mΩ)
    {B : Set E} (hB : MeasurableSet B) {f : Ω → ℝ≥0∞} (hf : Measurable[F] f)
    {H : Set Ω} (hH : MeasurableSet[F] H) :
    ∫⁻ x in H ∩ Y ⁻¹' B, f x ∂P = ∫⁻ x in H, L x B * f x ∂P := by
  have hweight := (h B hB).1
  have hm : (P.restrict (Y ⁻¹' B)).trim hF =
      (P.trim hF).withDensity (fun x => L x B) := by
    apply @Measure.ext _ F
    intro U hU
    rw [trim_measurableSet_eq hF hU, Measure.restrict_apply (hF U hU), (h B hB).2 U hU,
      withDensity_apply _ hU, restrict_trim hF P hU, lintegral_trim hF hweight]
  rw [← Measure.restrict_restrict (hF H hH), ← lintegral_trim hF hf,
    ← restrict_trim hF _ hH, hm, setLIntegral_withDensity_eq_setLIntegral_mul (P.trim hF) hweight hf hH,
    restrict_trim hF _ hH, lintegral_trim hF (hweight.mul hf)]
  rfl

variable [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem measure_partition (P : Measure Ω) (J : Ω → I) (hJ : Measurable J) (H : Set Ω) :
    P H = ∑ i, P (H ∩ J ⁻¹' {i}) := by
  have h := sum_measure_preimage_singleton (μ := P.restrict H) Finset.univ
    (fun i _ => hJ (measurableSet_singleton i))
  simpa only [Finset.coe_univ, preimage_univ, Measure.restrict_apply_univ,
    Measure.restrict_apply (hJ (measurableSet_singleton _)), inter_comm H] using h.symm

theorem lintegral_partition (P : Measure Ω) (J : Ω → I) (hJ : Measurable J) (H : Set Ω)
    (f : Ω → ℝ≥0∞) : ∫⁻ x in H, f x ∂P = ∑ i, ∫⁻ x in H ∩ J ⁻¹' {i}, f x ∂P := by
  have hm : ∑ i, (P.restrict H).restrict (J ⁻¹' {i}) = P.restrict H := by
    ext U hU
    simpa only [sum_apply, Measure.restrict_apply hU] using
      (measure_partition (P.restrict H) J hJ U).symm
  rw [← lintegral_finsetSum_measure]
  congr 1
  simpa only [Measure.restrict_restrict (hJ (measurableSet_singleton _)), inter_comm H] using hm.symm

/-- Select one of finitely many conditional laws using information already known. -/
theorem HasStepLaw.selectFinite (hF : F ≤ mΩ) {J : Ω → I} (hJ : Measurable[F] J)
    {Z : I → Ω → E} {K : I → Ω → Measure E} (h : ∀ i, HasStepLaw P F (Z i) (K i)) :
    HasStepLaw P F (fun x => Z (J x) x) (fun x => K (J x) x) := by
  intro B hB
  have hx (i : I) := (h i B hB).1
  refine ⟨(measurable_from_prod_countable_left (f := fun p : Ω × I => K p.2 p.1 B)
    hx).comp (measurable_id.prodMk hJ), ?_⟩
  intro H hH
  have hJ' := hJ.mono hF le_rfl
  rw [measure_partition P J hJ', lintegral_partition P J hJ']
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hJ (measurableSet_singleton i)
  have hset : (H ∩ (fun x => Z (J x) x) ⁻¹' B) ∩ J ⁻¹' {i} =
      (H ∩ J ⁻¹' {i}) ∩ Z i ⁻¹' B := by
    ext x
    change ((_ ∧ _) ∧ J x = i) ↔ (_ ∧ J x = i) ∧ _
    by_cases hj : J x = i <;> simp [hj]
  rw [hset, (h i B hB).2 _ (hH.inter hi)]
  apply setLIntegral_congr_fun (hF _ (hH.inter hi))
  intro x hx
  simp [show J x = i from hx.2]

/-- Remove a finite intermediate draw from the conditioning information. -/
theorem HasStepLaw.eliminateFinite (hF : F ≤ mΩ) {J : Ω → I} (hJ : Measurable J)
    {W : Ω → Measure I} (hW : HasStepLaw P F J W)
    {Z : Ω → E} {K : I → Ω → Measure E}
    (hK : ∀ i B, MeasurableSet B → Measurable[F] fun x => K i x B)
    (hZ : HasStepLaw P (F ⊔ information J) Z (fun x => K (J x) x)) :
    HasStepLaw P F Z (fun x => ∑ i, W x {i} • K i x) := by
  intro B hB
  have hw (i : I) := (hW {i} (measurableSet_singleton i)).1
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (hw i).mul (hK i B hB)), ?_⟩
  intro H hH
  rw [measure_partition P J hJ, lintegral_finsetSum (f := fun i x => W x {i} * K i x B) Finset.univ (fun i _ => ((hw i).mul (hK i B hB)).mono hF le_rfl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : MeasurableSet[F ⊔ information J] (J ⁻¹' {i}) :=
    (comap_measurable J |>.mono le_sup_right le_rfl) (measurableSet_singleton i)
  have hHi : MeasurableSet[F ⊔ information J] (H ∩ J ⁻¹' {i}) :=
    (le_sup_left (α := MeasurableSpace Ω) H hH).inter hi
  rw [inter_right_comm, (hZ B hB).2 _ hHi, ← hW.setLIntegral_event hF (measurableSet_singleton i) (hK i B hB) hH]
  refine setLIntegral_congr_fun ((hF _ hH).inter (hJ (measurableSet_singleton i))) fun x hx => ?_
  simp [show J x = i from hx.2]

end CQL.Probability
