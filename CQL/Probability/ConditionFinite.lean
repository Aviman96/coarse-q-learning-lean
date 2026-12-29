module

public import CQL.Probability.StepLaw
public import CQL.Probability.ReducedTransition

/-!
# Conditioning on an additional finite observation

On the event that a new finite observation takes value `i`, every event in
the enlarged information agrees with an event in the earlier information.
This gives a set-integral disintegration without division by point masses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace CQL.Probability

variable {Ω I E : Type*} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace I]
variable [MeasurableSpace E] {P : Measure Ω}

omit mΩ in
private theorem fiber_trace (J : Ω → I) {H : Set Ω}
    (hH : MeasurableSet[F ⊔ information J] H) (i : I) :
    ∃ U : Set Ω, MeasurableSet[F] U ∧ H ∩ J ⁻¹' {i} = U ∩ J ⁻¹' {i} := by
  have heq : F ⊔ information J = (F.prod inferInstance).comap (fun x => (x,J x)) := by
    change _ = (F.comap Prod.fst ⊔ MeasurableSpace.comap Prod.snd _).comap _
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    change F ⊔ information J = F.comap id ⊔ information J
    rw [MeasurableSpace.comap_id]
  rw [heq, MeasurableSpace.measurableSet_comap] at hH
  obtain ⟨C,hC,rfl⟩ := hH
  have hpair : @Measurable Ω (Ω × I) F (F.prod inferInstance) (fun x => (x,i)) :=
    (@measurable_id Ω F).prodMk measurable_const
  refine ⟨(fun x => (x,i)) ⁻¹' C, hpair hC, ?_⟩
  ext x
  change ((x,J x) ∈ C ∧ J x = i) ↔ ((x,i) ∈ C ∧ J x = i)
  by_cases hi : J x = i <;> simp [hi]

/-- Disintegrate a joint event against the conditional weights of the finite
coordinate. The weights may vanish on arbitrary history events. -/
theorem HasStepLaw.givenFinite [Fintype I] [MeasurableSingletonClass I]
    {J : Ω → I} {Z : Ω → E} {W : Ω → Measure I} {K : I → Ω → Measure E}
    (hF : F ≤ mΩ) (hJ : Measurable J) (hW : HasStepLaw P F J W)
    (hK : ∀ i B, MeasurableSet B → Measurable[F] fun x => K i x B)
    (hjoint : ∀ i B, MeasurableSet B → ∀ H, MeasurableSet[F] H →
      P ((H ∩ J ⁻¹' {i}) ∩ Z ⁻¹' B) = ∫⁻ x in H, W x {i} * K i x B ∂P) :
    HasStepLaw P (F ⊔ information J) Z (fun x => K (J x) x) := by
  intro B hB
  have hJ' : Measurable[F ⊔ information J] J := (comap_measurable J).mono le_sup_right le_rfl
  have hG : F ⊔ information J ≤ mΩ := sup_le hF hJ.comap_le
  have hm (i : I) : Measurable[F ⊔ information J] (fun x => K i x B) :=
    (hK i B hB).mono le_sup_left le_rfl
  refine ⟨(measurable_from_prod_countable_left (f := fun p : Ω × I => K p.2 p.1 B) hm).comp
    ((@measurable_id Ω (F ⊔ information J)).prodMk hJ'), ?_⟩
  intro H hH
  rw [measure_partition P J hJ, lintegral_partition P J hJ]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨U,hU,htrace⟩ := fiber_trace J hH i
  rw [inter_right_comm, htrace, hjoint i B hB U hU,
    ← hW.setLIntegral_event hF (measurableSet_singleton i) (hK i B hB) hU, ← htrace]
  refine setLIntegral_congr_fun ((hG _ hH).inter (hJ (measurableSet_singleton i))) fun x hx => ?_
  simp [show J x = i from hx.2]

end CQL.Probability
