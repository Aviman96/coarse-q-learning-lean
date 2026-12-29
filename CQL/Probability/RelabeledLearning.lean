module

public import CQL.Probability.JointStabilityTransfer
public import CQL.Probability.ConstantTargetLearning
public import CQL.Dynamics.TreeRelabel

/-! F.10 and G.1. An objectively sampled harmonic process on any physical
realization of a reduced payoff table inherits that table's joint GAS point. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace CQL.Probability
variable {I A S Ω : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype S] [DecidableEq S] [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws A} {κ : Prior S} {v₀ : Valuation S} {β : Sensitivity} {M₂ : ℝ}

theorem ObjectiveSampling.converges_of_relabeled_stability (sample : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) {T : ReducedTree I} {e : D.ActiveClass ≃ I} (h : TableRelabel D.reducedTree T e)
    (v : Valuation I) (stable : GloballyAsymptoticallyStable (jointStateDomain I) (IsJointTrajectoryOn T β) (v,propensity T β v)) :
    ConvergesTo D X P β κ v₀ (v ∘ e) :=
  sample.joint_converges_of_global_stability hm (h.joint_global β v stable)

end CQL.Probability
