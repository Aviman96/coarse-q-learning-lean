module

public import CQL.Probability.ReducedTransition

/-!
# Marginals of the reduced transition

At zero mass or an unavailable class the joint weight vanishes. On all
other incidences the mixture has mass one. These two facts suffice for
the physical-to-observed disintegration at every valuation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CQL.Probability

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S) (R : RewardLaws A)

omit [Fintype S] in
theorem rawMenuMass_menu_nonempty {w : Finset S} (hw : 0 < rawMenuMass D w) : w.Nonempty := by
  obtain ⟨p,hp,_⟩ := (Finset.sum_pos_iff_of_nonneg fun p _ => D.mass_nonneg p).mp hw
  rw [← (Finset.mem_filter.mp hp).2]
  exact p.property.image _

omit [Fintype S] in
theorem weighted_mixture_univ (β : Sensitivity) (v : Valuation S) (w : Finset S) (s : S) :
    ENNReal.ofReal (rawMenuMass D w * logit β v w s) * mixture D R w s univ =
      ENNReal.ofReal (rawMenuMass D w * logit β v w s) := by
  rcases (rawMenuMass_nonneg D w).eq_or_lt with hw | hw
  · simp [← hw]
  by_cases hs : s ∈ w
  · let := mixture_probability D R hw hs
    simp
  · simp [hs]

variable [MeasurableSpace S]

open scoped Classical in
theorem reducedStep_menu_event (β : Sensitivity) (v : Valuation S) (w : Finset S)
    {C : Set S} {B : Set ℝ} (hC : MeasurableSet C) (hB : MeasurableSet B) :
    reducedStep D R β v ({w} ×ˢ (C ×ˢ B)) =
      ∑ s : S, if s ∈ C then ENNReal.ofReal (rawMenuMass D w * logit β v w s) * mixture D R w s B else 0 := by
  classical
  rw [reducedStep_apply D R β v ((measurableSet_singleton w).prod (hC.prod hB))]
  have pre (u : Finset S) (s : S) :
      (fun r : ℝ => (u,s,r)) ⁻¹' ({w} ×ˢ (C ×ˢ B)) = if u = w then if s ∈ C then B else ∅ else ∅ := by
    ext r
    by_cases hu : u = w <;> by_cases hs : s ∈ C <;> simp [hu,hs]
  simp_rw [pre]
  rw [Finset.sum_eq_single w]
  · apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s ∈ C <;> simp [hs]
  · intro u _ hu
    simp [hu]
  · simp

theorem reducedStep_menu_choice_reward (β : Sensitivity) (v : Valuation S) (w : Finset S)
    (s : S) [MeasurableSingletonClass S] {B : Set ℝ} (hB : MeasurableSet B) :
    reducedStep D R β v ({w} ×ˢ ({s} ×ˢ B)) =
      ENNReal.ofReal (rawMenuMass D w * logit β v w s) * mixture D R w s B := by
  rw [reducedStep_menu_event D R _ _ _ (measurableSet_singleton _) hB]
  simp

theorem reducedStep_menu_choice (β : Sensitivity) (v : Valuation S) (w : Finset S)
    {C : Set S} (hC : MeasurableSet C) :
    reducedStep D R β v ({w} ×ˢ (C ×ˢ (univ : Set ℝ))) =
      ENNReal.ofReal (rawMenuMass D w) * classLaw β v w C := by
  classical
  rw [reducedStep_menu_event D R _ _ _ hC MeasurableSet.univ]
  simp only [weighted_mixture_univ]
  simp only [classLaw, sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hC, Set.indicator, Pi.one_apply, mul_ite, mul_one, mul_zero,
    ENNReal.ofReal_mul (rawMenuMass_nonneg D w), Finset.mul_sum]

theorem reducedStep_menu_marginal (β : Sensitivity) (v : Valuation S) :
    (reducedStep D R β v).map Prod.fst = reducedMenuLaw D := by
  apply Measure.ext_of_singleton
  intro w
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _), reducedMenuLaw_singleton]
  have hset : (Prod.fst : Observation S → Finset S) ⁻¹' {w} =
      {w} ×ˢ ((univ : Set S) ×ˢ (univ : Set ℝ)) := by ext z; simp
  rw [hset, reducedStep_menu_choice D R β v w MeasurableSet.univ]
  rcases (rawMenuMass_nonneg D w).eq_or_lt with hw | hw
  · simp [← hw]
  · simp only [classLaw, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => logit_nonneg β v w s),
      sum_logit_univ β v (rawMenuMass_menu_nonempty D hw), ENNReal.ofReal_one, mul_one]

theorem reducedStep_pair_weight [MeasurableSingletonClass S] (β : Sensitivity) (v : Valuation S)
    (i : Finset S × S) :
    (reducedStep D R β v).map (fun z => (z.1,z.2.1)) {i} =
      ENNReal.ofReal (rawMenuMass D i.1 * logit β v i.1 i.2) := by
  rw [Measure.map_apply (measurable_fst.prodMk measurable_snd.fst) (measurableSet_singleton _)]
  have hset : (fun z : Observation S => (z.1,z.2.1)) ⁻¹' {i} = {i.1} ×ˢ ({i.2} ×ˢ (univ : Set ℝ)) := by
    ext z
    simp [Prod.ext_iff]
  rw [hset, reducedStep_menu_choice_reward D R _ _ _ _ MeasurableSet.univ, weighted_mixture_univ]

end CQL.Probability
