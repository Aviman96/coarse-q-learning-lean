module

public import CQL.Probability.EscapePathStep

/-!
# Square-integrable histories and raw projected draws

These bounds apply separately at each fixed time, without uniform
boundedness of the valuation process or of its observed rewards.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
namespace CQL.Cycling.Robust
open Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private theorem state_memLp {Z : Ω → State}
    (hm : Measurable Z) (ha : ∀ i, MemLp (fun x => (Z x).1 i) 2 P)
    (hb : ∀ i, MemLp (fun x => (Z x).2 i) 2 P) : MemLp Z 2 P := by
  let d (i : Classes) (x : Ω) := ‖(Z x).1 i‖ + ‖(Z x).2 i‖
  have hd : MemLp (fun x => ∑ i, d i x) 2 P :=
    memLp_finsetSum (f := d) Finset.univ fun i _ => (ha i).norm.add (hb i).norm
  refine hd.mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
  have hp (i : Classes) : 0 ≤ d i x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have he (i : Classes) : d i x ≤ ∑ j, d j x :=
    Finset.single_le_sum (f := fun j => d j x) (fun j _ => hp j) (Finset.mem_univ _)
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hp i)
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg hn, pi_norm_le_iff_of_nonneg hn]
  exact ⟨fun i => (le_add_of_nonneg_right (norm_nonneg _)).trans (he i),
    fun i => (le_add_of_nonneg_left (norm_nonneg _)).trans (he i)⟩

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [IsProbabilityMeasure P]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {R : RewardLaws A}
  {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
  (e : D.ActiveClass ≃ Classes)

include hs hm

theorem escapeDraw_memLp (n : ℕ) : MemLp (escapeDraw D e X n) 2 P := by
  let := hs.classDiscrete
  have hi (s : S) : Measurable (choiceIndicator X n s) := by
    have hi' : Measurable[hs.filtration (n+1)] (choiceIndicator X n s) :=
      Measurable.ite ((historyInfo_eval (physical X) (Nat.lt_succ_self n)).snd.fst
        (measurableSet_singleton s)) measurable_const measurable_const
    exact hi'.mono (hs.filtration.le _) le_rfl
  have hu (s : S) : MemLp (choiceIndicator X n s) 2 P :=
    MemLp.of_bound (hi s).aestronglyMeasurable 1
      (.of_forall fun x => by unfold choiceIndicator visitIndicator; split <;> norm_num)
  refine state_memLp ?_ (fun i => hu (e.symm i).val)
    (fun i => hs.indicatedReward_memLp hm n (e.symm i).val)
  unfold escapeDraw
  apply Measurable.prodMk
  · exact Measurable.of_eval (fun i => hi (e.symm i).val)
  · exact Measurable.of_eval (fun i => (hi (e.symm i).val).mul (hs.rewardMeasurable n))

theorem escapeNoise_memLp (n : ℕ) : MemLp (escapeNoise D e X β κ v₀ n) 2 P := by
  have hc := hs.choiceInnovation_moments n
  have hr := hs.rewardInnovation_moments hm n
  refine state_memLp ?_ (fun i => (hc (e.symm i)).2.1) (fun i => (hr (e.symm i)).2.1)
  unfold escapeNoise
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => (hc (e.symm i)).1.mono (hs.filtration.le _) le_rfl
  · exact Measurable.of_eval fun i => (hr (e.symm i)).1.mono (hs.filtration.le _) le_rfl

theorem escapeState_memLp (n : ℕ) : MemLp (escapeState D e X κ v₀ n) 2 P := by
  induction n with
  | zero =>
    unfold escapeState jointObservationState retainedValue pathValue retainedFrequency visitsBefore
    simp only [learningValuation,
      Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    exact memLp_const _
  | succ n ih =>
    rw [show escapeState D e X κ v₀ (n+1) = _ from funext (escapeState_step D e X κ v₀ n)]
    exact ih.add (((escapeDraw_memLp hs hm e n).sub ih).const_smul (commonGain (retainedPrior D κ) n))

theorem escapePosition_memLp (L : State →L[ℝ] (ℝ × ℝ)) (p : State) (n : ℕ) :
    MemLp (escapePosition D e X κ v₀ L p n) 2 P :=
  ((escapeState_memLp hs hm e n).sub (memLp_const p)).continuousLinearMap_comp L

theorem escapeJump_memLp (L : State →L[ℝ] (ℝ × ℝ)) (n : ℕ) :
    MemLp (escapeJump D e X κ v₀ L n) 2 P :=
  ((escapeDraw_memLp hs hm e n).sub (escapeState_memLp hs hm e n)).continuousLinearMap_comp L

end CQL.Cycling.Robust
