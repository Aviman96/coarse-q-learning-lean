module

public import CQL.Probability.OneClassConvergence
public import CQL.Dynamics.TwoMenuJoint

/-!
# Harmonic learning with at most two supported class menus

December C.6, lines 3982–3988 and 4107–4108. The support bound
is after reducing all physical menus and discarding zero mass.
-/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- The equilibrium witness can depend on the sampled path. -/
theorem ObjectiveSampling.joint_converges_of_twoMenus
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hs : D.reducedTree.support.menus.card ≤ 2) :
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p,propensity D.reducedTree β p)) :=
  h.joint_converges_of_chain_singleton hm (fun _ hK => hK.eq_singleton_of_twoMenus hs)

end CQL.Probability
