module

public import CQL.Dynamics.CompetitiveAllLevels
public import CQL.Probability.CompetitiveConvergence

/-!
# Almost sure convergence at every finite sensitivity

The actual joint observation state converges on a single full-measure
event under the maintained sampling and moment assumptions. No
regularity, countability or uniqueness is required of the model.
-/

@[expose] public section
open Filter MeasureTheory
open scoped Topology
namespace CQL.Probability.ObjectiveSampling
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

theorem competitive_all (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (hb : ConstantCompetitivePayoffs D.reducedTree) :
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p,propensity D.reducedTree β p)) :=
  h.competitive_limit hm hb (countable_sveSet D.reducedTree β)

end CQL.Probability.ObjectiveSampling
