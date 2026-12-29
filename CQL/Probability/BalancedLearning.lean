module

public import CQL.Dynamics.BalancedJoint
public import CQL.Probability.JointStabilityTransfer

/-!
# Harmonic visit-count learning in a balanced binary tree

December 24, Proposition I.1, physical pp. 148–149, lines 9430–9431
and 9465–9467. The hypotheses on the centered means concern the reduced
tree. The observations and moment condition concern the original draws.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.ObjectiveSampling

open Filter MeasureTheory
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S}
    {v₀ : Valuation S} {M₂ c : ℝ}

/-- The actual retained valuation and empirical frequency pair converges
on one full-measure event for each fixed model, sensitivity and prior. -/
theorem balanced_limit (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (hb : Balanced D.reducedTree c) :
    ∀ᵐ w ∂P, Tendsto (jointObservationState D X κ v₀ w) atTop
      (𝓝 ((fun _ => c),(fun s => availability D.reducedTree s / 2))) :=
  h.joint_converges_of_global_stability hm (hb.joint_global β)

/-- Subtracting the midpoint from the observed valuations gives exactly
the centered zero-vector limit, with the original retained counts. -/
theorem balanced_centered_limit (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (hb : Balanced D.reducedTree c) :
    ∀ᵐ w ∂P, Tendsto (fun n => (retainedValue D X κ v₀ n w - (fun _ => c),
      retainedFrequency D κ X n w)) atTop (𝓝 (0,(fun s => availability D.reducedTree s / 2))) := by
  filter_upwards [h.balanced_limit hm hb] with w hw
  simpa only [jointObservationState,sub_self] using
    (hw.fst_nhds.sub_const (fun _ => c)).prodMk_nhds hw.snd_nhds

end CQL.Probability.ObjectiveSampling
