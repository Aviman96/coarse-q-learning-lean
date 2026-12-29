module

public import CQL.Probability.OneClassConvergence
public import CQL.Dynamics.SmallSupportChainSets

/-!
# Harmonic convergence with at most two classes or four alternatives

December 24, Appendix C, lines 4102–4107, physical p. 78. The first
two size bounds concern active classes and supported physical alternatives.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- Both targets may vary when there are two active classes. -/
theorem ObjectiveSampling.joint_converges_of_twoClasses
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hc : Fintype.card D.ActiveClass ≤ 2) :
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p, propensity D.reducedTree β p)) :=
  h.joint_converges_of_chain_singleton hm (fun _ hK => hK.eq_singleton_of_twoClasses hc)

/-- The count uses only the union of positive-mass physical menus.
Any cover of that union with at most four elements suffices. -/
theorem ObjectiveSampling.joint_converges_of_four_supported
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (B : Finset A) (hB : B.card ≤ 4) (covers : ∀ ψ, 0 < D.mass ψ → ψ.val ⊆ B) :
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p, propensity D.reducedTree β p)) := by
  by_cases small : Fintype.card D.ActiveClass ≤ 2
  · exact h.joint_converges_of_twoClasses hm small
  obtain ⟨j,hj⟩ := D.oneClass_assessment_of_supported_card B (by omega) covers
  refine h.joint_converges_of_oneClass hm ⟨j,fun i hi => ?_⟩
  obtain ⟨d,hd⟩ := hj i hi
  exact ⟨d,hd β⟩

end CQL.Probability
