module

public import CQL.Probability.ObjectiveTransition
public import CQL.Probability.ObservedKernels
public import Mathlib.MeasureTheory.Measure.Support

/-! December 24, Appendix A.10, lines 2495–2509, physical p. 57.
Finite words of supported physical events have positive probability
under the actual adaptive process. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology

namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- A specified menu, class, implemented representative and reward support
point. Every weight used by the physical sampling mechanism is positive. -/
structure EntryLetter (D : ObjectiveModel A S) (R : RewardLaws A) where
  menu : PhysicalMenu A
  label : S
  arm : A
  value : ℝ
  menu_pos : 0 < D.mass menu
  available : arm ∈ representatives D.classOf menu label
  implements : 0 < D.implementation.weight menu label arm
  supported : value ∈ (R.law arm).support

variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S}

def EntryLetter.cylinder (l : EntryLetter D R) (ε : ℝ) : Set (ObjectiveObservation A S) :=
  {l.menu} ×ˢ {l.label} ×ˢ {l.arm} ×ˢ Metric.ball l.value ε

def wordEvent (X : Draws Ω A S) {n : ℕ} (word : Fin n → EntryLetter D R) (ε : ℝ) : Set Ω :=
  {x | ∀ k, physical X k.val x ∈ (word k).cylinder ε}

variable [MeasurableSpace A] [MeasurableSpace S]

omit [Fintype S] in
theorem EntryLetter.measurableSet_cylinder [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    (l : EntryLetter D R) (ε : ℝ) : MeasurableSet (l.cylinder ε) :=
  (measurableSet_singleton _).prod ((measurableSet_singleton _).prod
    ((measurableSet_singleton _).prod measurableSet_ball))

/-- Every finite valuation gives a strictly positive one-step probability.
A bound uniform over histories is unnecessary. -/
theorem EntryLetter.cylinder_pos [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    (l : EntryLetter D R) (β : Sensitivity) (v : Valuation S) {ε : ℝ} (hε : 0 < ε) :
    0 < physicalStep D R β v (l.cylinder ε) := by
  rw [physicalStep_apply D R β v (l.measurableSet_cylinder ε)]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_univ l.menu))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le)
    (Finset.mem_univ l.label))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => zero_le) l.available)
  have hc := (logit_pos_iff β v _ l.label).mpr
    ((representatives_nonempty_iff _ _ _).mp ⟨l.arm, l.available⟩)
  refine (mul_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos l.menu_pos hc) l.implements)).ne' ?_).bot_lt
  apply ne_of_gt
  exact (Measure.mem_support_iff_forall _).mp l.supported _ (Filter.mem_of_superset
    (Metric.ball_mem_nhds _ hε) (fun _ hr => ⟨rfl, rfl, rfl, hr⟩))

omit [Fintype S] in
theorem measurableSet_wordEvent [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    (X : Draws Ω A S) {n : ℕ} (word : Fin n → EntryLetter D R) (ε : ℝ) :
    MeasurableSet[beforeMenu X n] (wordEvent X word ε) := by
  unfold wordEvent
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun k => historyInfo_eval (physical X) k.isLt
    ((word k).measurableSet_cylinder ε)

variable [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

/-- Every finite prescription of supported physical events, with rewards
in open intervals of a common positive radius, has positive probability. -/
theorem ObjectiveSampling.finite_word_pos (h : ObjectiveSampling D R X P β κ v₀)
    {n : ℕ} (word : Fin n → EntryLetter D R) {ε : ℝ} (hε : 0 < ε) :
    0 < P (wordEvent X word ε) := by
  let := h.classDiscrete
  let := h.armDiscrete
  induction n with
  | zero =>
    have he : wordEvent X word ε = univ := eq_univ_of_forall fun _ k => Fin.elim0 k
    rw [he, measure_univ]
    exact one_pos
  | succ n ih =>
    let w := fun i : Fin n => word i.castSucc
    let l := word (Fin.last n)
    have he : wordEvent X word ε = wordEvent X w ε ∩ physical X n ⁻¹' l.cylinder ε := by
      ext x
      exact Fin.forall_fin_succ'
    let f := fun x => physicalStep D R β (valueAtHistory κ v₀ (past (observed D X) n x))
      (l.cylinder ε)
    obtain ⟨hm, hk⟩ := h.physicalStepLaw n _ (l.measurableSet_cylinder ε)
    rw [he, hk _ (measurableSet_wordEvent X w ε)]
    apply (lintegral_pos_iff_support (hm.mono (h.beforeMenu_le n) le_rfl)).mpr
    have hs : Function.support f = univ := eq_univ_of_forall fun _ => (l.cylinder_pos β _ hε).ne'
    change 0 < P.restrict (wordEvent X w ε) (Function.support f)
    rw [hs, Measure.restrict_apply_univ]
    exact ih w

end CQL.Probability
