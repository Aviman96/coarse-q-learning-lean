module

public import CQL.Probability.CalendarReward
public import CQL.Probability.ObservedMarginals

/-!
# Signed contributions from one incidence at the full pre-menu history

December 24, A.10, lines 2553–2583. Observing the physical draw
identifies the reduced triple. We push forward its one-period law
without discarding any of the physical history before the menu.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- The event of observing this class menu and this class. -/
def incidenceCell (w : Finset S) (s : S) : Set (Observation S) :=
  {w} ×ˢ ({s} ×ˢ (univ : Set ℝ))

omit [Fintype A] [DecidableEq A] [DecidableEq S] [MeasurableSpace A] mΩ in
theorem measurableSet_incidenceCell [MeasurableSingletonClass S] (w : Finset S) (s : S) :
    MeasurableSet (incidenceCell w s) :=
  (measurableSet_singleton _).prod ((measurableSet_singleton _).prod MeasurableSet.univ)

omit [MeasurableSpace A] mΩ in
theorem reducedStep_incidence_map [MeasurableSingletonClass S]
    (D : ObjectiveModel A S) (R : RewardLaws A) (β : Sensitivity) (V : Valuation S)
    (w : Finset S) (s : S) :
    ((reducedStep D R β V).restrict (incidenceCell w s)).map (fun y => y.2.2) =
      ENNReal.ofReal (rawMenuMass D w * logit β V w s) • mixture D R w s := by
  ext B hB
  have he : (fun y : Observation S => y.2.2) ⁻¹' B ∩ incidenceCell w s =
      {w} ×ˢ ({s} ×ˢ B) := by
    ext y
    simp [incidenceCell, and_comm, and_left_comm, and_assoc]
  rw [Measure.map_apply measurable_snd.snd hB, Measure.restrict_apply (measurable_snd.snd hB),
    he, reducedStep_menu_choice_reward D R β V w s hB, smul_apply, smul_eq_mul]

omit [MeasurableSpace A] mΩ in
theorem reducedStep_incidence_integral [MeasurableSingletonClass S]
    (D : ObjectiveModel A S) (R : RewardLaws A) (β : Sensitivity) (V : Valuation S)
    (w : Finset S) (s : S) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ y, (incidenceCell w s).indicator (fun z => g z.2.2) y ∂reducedStep D R β V) =
      rawMenuMass D w * logit β V w s * ∫ r, g r ∂mixture D R w s := by
  rw [integral_indicator (measurableSet_incidenceCell w s),
    ← integral_map (φ := fun z : Observation S => z.2.2) measurable_snd.snd.aemeasurable
      hg.aestronglyMeasurable,
    reducedStep_incidence_map, integral_smul_measure, ENNReal.toReal_ofReal
      (mul_nonneg (rawMenuMass_nonneg D w) (logit_nonneg β V w s)), smul_eq_mul]

variable [IsProbabilityMeasure P]

/-- At the full pre-menu sigma algebra the conditional integral factors
as incidence probability times the integral against the fixed mixture. -/
theorem ObjectiveSampling.incidence_condExp (h : ObjectiveSampling D R X P β κ v₀)
    (k : ℕ) (w : Finset S) (s : S) {g : ℝ → ℝ}
    (hg : Measurable g) (hi : Integrable (g ∘ reward X k) P) :
    P[(observed D X k ⁻¹' incidenceCell w s).indicator (g ∘ reward X k) | beforeMenu X k] =ᵐ[P]
      fun x => rawMenuMass D w * logit β (pathValue X κ v₀ k x) w s *
        ∫ r, g r ∂mixture D R w s := by
  let := h.classDiscrete
  let V (x : Ω) := valueAtHistory κ v₀ (past (observed D X) k x)
  have hl : HasStepLaw P (beforeMenu X k) (observed D X k)
      (fun x => reducedStep D R β (V x)) := by
    have hu := (h.physicalStepLaw k).map (measurable_observe D)
    simp only [map_physicalStep_observe] at hu
    exact hu
  have hp (x : Ω) : IsProbabilityMeasure (reducedStep D R β (V x)) := by
    rw [← map_physicalStep_observe D R]
    let := physicalStep_probability D R β (V x)
    constructor
    rw [Measure.map_apply (measurable_observe D) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  let G := (incidenceCell w s).indicator (fun y => g y.2.2)
  have hG : Measurable G :=
    (hg.comp measurable_snd.snd).indicator (measurableSet_incidenceCell w s)
  have he : G ∘ observed D X k =
      (observed D X k ⁻¹' incidenceCell w s).indicator (g ∘ reward X k) := by
    funext x
    change (incidenceCell w s).indicator (fun y => g y.2.2) (observed D X k x) = _
    by_cases hx : observed D X k x ∈ incidenceCell w s
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ observed D X k ⁻¹' incidenceCell w s from hx)]
      rfl
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (show x ∉ observed D X k ⁻¹' incidenceCell w s from hx)]
  have hint : Integrable (G ∘ observed D X k) P := by
    rw [he]
    exact hi.indicator (h.observedMeasurable k (measurableSet_incidenceCell w s))
  rw [← he]
  refine (hl.condExp_integral (h.beforeMenu_le k) (h.observedMeasurable k) hp hG hint).trans ?_
  refine .of_forall fun x => ?_
  change (∫ y, G y ∂reducedStep D R β (V x)) = _
  rw [show V x = _ by exact valueAtHistory_past κ v₀ (observed D X) k x]
  exact reducedStep_incidence_integral D R β _ w s hg

end CQL.Probability
