module

public import CQL.Dynamics.GlobalAttraction
public import CQL.Probability.JointLimitSet

/-! ## Almost-sure harmonic convergence to a globally asymptotically stable joint point

Corollary A.6, Appendix lines 385–403, physical p. 51. The limiting set is
that of the actual sequence of retained-label valuations and frequencies.
The compact set and all deterministic estimates may depend on the realized path.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- Full path convergence on actual observed histories follows from GAS of the joint
point. The compact limit set is carried onto itself at every forward time. -/
theorem ObjectiveSampling.joint_converges_of_global_stability
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    {p : Valuation D.ActiveClass × Valuation D.ActiveClass}
    (hg : GloballyAsymptoticallyStable (jointStateDomain D.ActiveClass)
      (IsJointTrajectoryOn D.reducedTree β) p) :
    ∀ᵐ x ∂P, Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 p) := by
  filter_upwards [h.jointLimitSet hm,h.compact_joint_path hm] with x hlim htrap
  obtain ⟨hn,hc,_,hd,hi,_⟩ := hlim
  have hsingle := hg.compact_invariant_eq_singleton hc hd hn hi
  obtain ⟨K,hK,_,_,hmem⟩ := htrap
  apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem)
  intro y _ hy
  obtain ⟨j,hj,hlimit⟩ := hy.tendsto_subseq
  have hyl : y ∈ subsequentialLimits (jointObservationState D X κ v₀ x) := ⟨j,hj,hlimit⟩
  exact Set.mem_singleton_iff.mp (hsingle ▸ hyl)

end CQL.Probability
