module

public import CQL.Probability.EscapePath
public import CQL.Examples.RobustTree
import Mathlib.Tactic.Linarith

/-!
# The realized and predictable parts of a retained step

December 24, E.2 and Main Theorem 7(iii). These equalities hold even on
histories outside the probability-one set of retained choices. Here the
retained gain and the positive frequencies use all the retained prior mass.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace CQL.Cycling.Robust
open Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  (D : ObjectiveModel A S) (e : D.ActiveClass ≃ Classes)
  (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S)

def escapeNoise (n : ℕ) (x : Ω) : State :=
  (fun i => choiceInnovation D X β κ v₀ (e.symm i) n x,
    fun i => rewardInnovation D X β κ v₀ (e.symm i) n x)

theorem escapeState_step (n : ℕ) (x : Ω) :
    escapeState D e X κ v₀ (n+1) x = escapeState D e X κ v₀ n x +
      commonGain (retainedPrior D κ) n • (escapeDraw D e X n x - escapeState D e X κ v₀ n x) := by
  let := D.reducedSupport.nonempty_class
  have hd := calendarDecomposition D X 0 κ v₀ x n
  have hp : retainedFrequency D κ X n x ∈ positiveFrequencyDomain D.ActiveClass :=
    mem_positiveFrequencyDomain.mpr fun s =>
      div_pos (prior_add_visitsBefore_pos κ _ _ _) (priorMass_add_time_pos _ _)
  dsimp only at hd
  rw [sufficientDrift_at_weightedValuation _ _ _ hp] at hd
  apply Prod.ext
  · funext i
    have hu := congrArg (fun z => z.1 (e.symm i)) hd
    simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, choiceInnovation] at hu
    simp only [escapeState, escapeDraw, jointToSufficient, TableRelabel.state, jointObservationState,
      Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply]
    linarith only [hu]
  · funext i
    have hu := congrArg (fun z => z.2 (e.symm i)) hd
    simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, rewardInnovation, Pi.mul_apply] at hu
    simp only [escapeState, escapeDraw, jointToSufficient, TableRelabel.state, jointObservationState,
      Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply, Pi.mul_apply]
    linarith only [hu]

theorem escapePosition_step (L : State →L[ℝ] (ℝ × ℝ)) (p : State) (n : ℕ) (x : Ω) :
    escapePosition D e X κ v₀ L p (n+1) x = escapePosition D e X κ v₀ L p n x +
      commonGain (retainedPrior D κ) n • escapeJump D e X κ v₀ L n x := by
  simp only [escapePosition, escapeJump, escapeState_step, add_sub_right_comm _ _ p,
    map_add, map_smul]

variable {D e}

theorem escapeDraw_eq {θ : Θ} (ht : TableRelabel D.reducedTree θ.tree e)
    (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) (n : ℕ) (x : Ω) :
    escapeDraw D e X n x =
      (θ.freq (shares β (retainedValue D X κ v₀ n x ∘ e.symm)),
       θ.weighted (shares β (retainedValue D X κ v₀ n x ∘ e.symm))) +
      escapeNoise D e X β κ v₀ n x := by
  rw [← θ.propensity_eq, ← θ.rewardMass_eq]
  apply Prod.ext
  · funext i
    have he := ht.propensity_eq β (retainedValue D X κ v₀ n x) (e.symm i)
    rw [e.apply_symm_apply] at he
    simp only [Prod.fst_add, Pi.add_apply, escapeDraw, escapeNoise, choiceInnovation, he]
    linarith
  · funext i
    have he := ht.rewardMass_eq β (retainedValue D X κ v₀ n x) (e.symm i)
    rw [e.apply_symm_apply] at he
    simp only [Prod.snd_add, Pi.add_apply, escapeDraw, escapeNoise, rewardInnovation, he]
    linarith

variable [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {R : RewardLaws A} {P : Measure Ω} {X β κ v₀}

theorem escapeState_measurable (hs : ObjectiveSampling D R X P β κ v₀)
    (e : D.ActiveClass ≃ Classes) (n : ℕ) :
    Measurable[beforeMenu X n] (escapeState D e X κ v₀ n) :=
  contDiff_jointToSufficient.continuous.measurable.comp
    ((TableRelabel.state_continuous e).measurable.comp (hs.jointState_measurable n))

end CQL.Cycling.Robust
