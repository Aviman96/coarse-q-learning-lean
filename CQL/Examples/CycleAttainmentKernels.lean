module

public import CQL.Examples.CycleAttainmentDraw

/-!
# Sampling the menu, choice, implementation and rewards

December 24, lines 149–205 and 1917–1932. The randomization maps here
realize the kernels of the physical model. We require the class maps
to take available values even on exceptional inputs, so the subsequent
implementation law is evaluated only on nonempty rows.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function unitInterval

namespace CQL.Cycling.Robust.Attainment.Sampling
open Probability

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S]

structure Responses (D : ObjectiveModel A S) (R : RewardLaws A) (β : Sensitivity) where
  menu : I → PhysicalMenu A
  menu_meas : Measurable menu
  menu_map : volume.map menu = physicalMenuLaw D
  choice : Valuation S × PhysicalMenu A → I → S
  choice_meas : Measurable (uncurry choice)
  choice_map : ∀ z, volume.map (choice z) = classLaw β z.1 (z.2.val.image D.classOf)
  choice_mem : ∀ z t, choice z t ∈ z.2.val.image D.classOf
  arm : PhysicalMenu A × S → I → A
  arm_meas : Measurable (uncurry arm)
  arm_map : ∀ z, z.2 ∈ z.1.val.image D.classOf →
    volume.map (arm z) = representativeLaw D z.1 z.2
  potential : A → I → ℝ
  potential_meas : ∀ a, Measurable (potential a)
  potential_map : ∀ a, volume.map (potential a) = R.law a

variable (D : ObjectiveModel A S) (R : RewardLaws A) (β : Sensitivity)

omit [Fintype S] [MeasurableSpace S] [MeasurableSpace A] in
private theorem menu_probability : IsProbabilityMeasure (physicalMenuLaw D) := by
  constructor
  simp only [physicalMenuLaw,sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => D.mass_nonneg p),D.sum_mass,ENNReal.ofReal_one]

omit [MeasurableSpace A] in
private theorem class_probability (z : Valuation S × PhysicalMenu A) :
    IsProbabilityMeasure (classLaw β z.1 (z.2.val.image D.classOf)) := by
  constructor
  simp only [classLaw,sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => logit_nonneg β _ _ s),
    sum_logit_univ β _ (z.2.property.image D.classOf),ENNReal.ofReal_one]

omit [Fintype S] [MeasurableSpace S] in
private theorem implementation_probability (p : PhysicalMenu A) (s : S)
    (hs : s ∈ p.val.image D.classOf) :
    IsProbabilityMeasure (representativeLaw D p s) := by
  constructor
  simp only [representativeLaw,sum_apply,smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => D.implementation.nonneg p s a),
    D.implementation.sum_one p s hs,ENNReal.ofReal_one]

variable [MeasurableSingletonClass A] [MeasurableSingletonClass S]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Selection off the menu is a null event for every state separately. -/
private theorem class_mem_ae (v : Valuation S) (p : PhysicalMenu A) :
    ∀ᵐ s ∂classLaw β v (p.val.image D.classOf), s ∈ p.val.image D.classOf := by
  rw [ae_iff]
  simp only [classLaw,sum_apply,smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : s ∈ p.val.image D.classOf
  · rw [Measure.dirac_apply,indicator_of_notMem (show s ∉ {s | ¬ s ∈ p.val.image D.classOf} from not_not.mpr hs),mul_zero]
  · simp [logit_of_notMem β v hs]

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem class_response [Nonempty S] :
    ∃ choice : Valuation S × PhysicalMenu A → I → S,
      Measurable (uncurry choice) ∧
      (∀ z, volume.map (choice z) = classLaw β z.1 (z.2.val.image D.classOf)) ∧
      ∀ z t, choice z t ∈ z.2.val.image D.classOf := by
  let k : Kernel (Valuation S × PhysicalMenu A) S :=
    ⟨fun z => classLaw β z.1 (z.2.val.image D.classOf),by
      apply measurable_from_prod_countable_left
      intro p
      change Measurable (fun v => classLaw β v (p.val.image D.classOf))
      unfold classLaw
      fun_prop⟩
  let : IsMarkovKernel k := ⟨class_probability D β⟩
  obtain ⟨f,hf,hl⟩ := k.exists_measurable_map_eq_unitInterval
  let ensure (ps : PhysicalMenu A × S) :=
    if ps.2 ∈ ps.1.val.image D.classOf then ps.2 else (ps.1.property.image D.classOf).choose
  refine ⟨fun z t => ensure (z.2,f z t),
    (Measurable.of_discrete (f := ensure)).comp (measurable_fst.snd.prodMk hf),?_,?_⟩
  · intro z
    change _ = k z
    rw [← hl z]
    apply Measure.map_congr
    have hm : ∀ᵐ s ∂volume.map (f z), s ∈ z.2.val.image D.classOf := by
      rw [hl]
      exact class_mem_ae D β z.1 z.2
    filter_upwards [ae_of_ae_map hf.of_uncurry_left.aemeasurable hm] with t ht
    exact ite_eq_left ht
  · intro z t
    dsimp only [ensure]
    split
    · assumption
    · exact (z.2.property.image D.classOf).choose_spec

private theorem arm_response [Nonempty A] :
    ∃ arm : PhysicalMenu A × S → I → A, Measurable (uncurry arm) ∧
      ∀ z, z.2 ∈ z.1.val.image D.classOf →
        volume.map (arm z) = representativeLaw D z.1 z.2 := by
  have hex (z : PhysicalMenu A × S) :
      ∃ g : I → A, Measurable g ∧ (z.2 ∈ z.1.val.image D.classOf →
        volume.map g = representativeLaw D z.1 z.2) := by
    by_cases h : z.2 ∈ z.1.val.image D.classOf
    · let := implementation_probability D z.1 z.2 h
      obtain ⟨g,hg,hL⟩ := (representativeLaw D z.1 z.2).exists_measurable_map_eq
      exact ⟨g,hg,fun _ => hL⟩
    exact ⟨fun _ => z.1.property.choose,measurable_const,fun h' => (h h').elim⟩
  choose arm hm hl using hex
  exact ⟨arm,measurable_from_prod_countable_right hm,hl⟩

theorem responses [Nonempty A] [Nonempty S] : Nonempty (Responses D R β) := by
  let : Nonempty (PhysicalMenu A) := ⟨⟨{Classical.arbitrary A},Finset.singleton_nonempty _⟩⟩
  let := menu_probability D
  obtain ⟨menu,hm,hl⟩ := (physicalMenuLaw D).exists_measurable_map_eq
  obtain ⟨choice,hc,hcl,hmem⟩ := class_response D β
  obtain ⟨arm,ha,hal⟩ := arm_response D
  let := R.probability
  choose potential hp hpl using fun a => (R.law a).exists_measurable_map_eq
  exact ⟨⟨menu,hm,hl,choice,hc,hcl,hmem,arm,ha,hal,potential,hp,hpl⟩⟩

end CQL.Cycling.Robust.Attainment.Sampling
