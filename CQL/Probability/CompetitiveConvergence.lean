module

public import CQL.Dynamics.CompetitiveConvergence
public import CQL.Probability.OneClassConvergence

/-!
# Harmonic convergence for competitive trees with countable fibers

The convergence concerns the actual valuations and empirical frequencies
on one full-measure event, under finite second moments. A limiting SVE is
selected separately on each path unless uniqueness is known.
-/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Probability.ObjectiveSampling
open Competitive Regularity
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

theorem competitive_limit (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (hb : ConstantCompetitivePayoffs D.reducedTree)
    (hc : (sveSet D.reducedTree β).Countable) :
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p,propensity D.reducedTree β p)) :=
  h.joint_converges_of_chain_singleton hm (fun _ hK => joint_singleton hK hb hc)

theorem competitive_regular (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (hb : ConstantCompetitivePayoffs D.reducedTree)
    (hr : Regular D.reducedTree β) :
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p,propensity D.reducedTree β p)) :=
  h.competitive_limit hm hb (finite_of_regular D.reducedTree hr).countable

theorem competitive_nonnegative (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) {b : D.ActiveClass → ℝ} (hb : Benchmark D.reducedTree b)
    (hd : ∀ i, 0 ≤ premium D.reducedTree b i) :
    ∃ p, IsSVE D.reducedTree β p ∧ (∀ r, IsSVE D.reducedTree β r → r = p) ∧
      ∀ᵐ x ∂P, Tendsto (jointObservationState D X κ v₀ x) atTop
        (𝓝 (p,propensity D.reducedTree β p)) := by
  obtain ⟨p,hp,he⟩ := unique_nonnegative β D.reducedTree hb hd
  refine ⟨p,hp,he,?_⟩
  filter_upwards [h.competitive_limit hm ((benchmark_iff _).mpr ⟨b,hb⟩)
    (nonnegative_countable hb hd β)] with x hx
  obtain ⟨q,hq,hl⟩ := hx
  exact he q hq ▸ hl

end CQL.Probability.ObjectiveSampling
