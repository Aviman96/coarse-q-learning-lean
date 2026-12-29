module

public import CQL.Probability.JointLimitSet
public import CQL.Dynamics.OneClassChainSet

/-!
# Harmonic convergence with one possibly varying assessment

December 24, Appendix C.5, lines 3957–3980, physical pp. 76–77.
The sample path is the original pair of retained valuations and historical
frequencies. Its limiting equilibrium may depend on the path.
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

/-- The A.5 transfer for families with possibly several equilibria. Only
the individual compact invariant chain sets need to be singletons. -/
theorem ObjectiveSampling.joint_converges_of_chain_singleton
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hs : ∀ K, IsJointChainSet D.reducedTree β K →
      ∃ p, IsSVE D.reducedTree β p ∧ K = {(p, propensity D.reducedTree β p)}) :
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p, propensity D.reducedTree β p)) := by
  filter_upwards [h.jointLimitSet hm, h.compact_joint_path hm] with x hlim htrap
  obtain ⟨hn,hc,_,hd,hi,hchain⟩ := hlim
  obtain ⟨p,hp,he⟩ := hs _ ⟨hn,hc,hd,hi,hchain⟩
  obtain ⟨K,hK,_,_,hmem⟩ := htrap
  refine ⟨p,hp,hK.tendsto_nhds_of_unique_mapClusterPt (.of_forall hmem) ?_⟩
  intro y _ hy
  obtain ⟨j,hj,hlimit⟩ := hy.tendsto_subseq
  have hyl : y ∈ subsequentialLimits (jointObservationState D X κ v₀ x) := ⟨j,hj,hlimit⟩
  exact mem_singleton_iff.mp (he ▸ hyl)

/-- C.5 at each fixed nonnegative sensitivity and every physical prior. -/
theorem ObjectiveSampling.joint_converges_of_oneClass
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hc : ∃ j : D.ActiveClass, ∀ i ≠ j, ∃ d : ℝ,
      ∀ w : Valuation D.ActiveClass, assessment D.reducedTree β w i = d) :
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p, propensity D.reducedTree β p)) := by
  obtain ⟨j,hc⟩ := hc
  refine h.joint_converges_of_chain_singleton hm (fun K hK => hK.eq_singleton_of_oneClass ⟨j,?_⟩)
  intro i hi
  obtain ⟨d,hd⟩ := hc i hi
  exact ⟨d,fun z _ => hd z.1⟩

end CQL.Probability
