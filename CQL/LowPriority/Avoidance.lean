module

public import CQL.Avoidance.FiniteUnion
public import CQL.Probability.SingletonClassification

/-! # Almost sure exclusion for the very same expanding equilibria -/

@[expose] public section
noncomputable section
namespace CQL.LowPriority
open Filter MeasureTheory Probability HighSingleton Set
open scoped Topology
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

theorem simultaneous_null (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    P {x | ∃ v, IsSVE D.reducedTree β v ∧ Expanding D.reducedTree β v ∧
      Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} = 0 := by
  refine measure_mono_null ?_ (Avoidance.unstable_null hs hm)
  rintro x ⟨v,hv,⟨w,hw,hr,_⟩,ht⟩
  exact ⟨v,hv,⟨w,hw,hr⟩,ht⟩

theorem individual_null (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    {v : Valuation D.ActiveClass} (hv : IsSVE D.reducedTree β v)
    (he : Expanding D.reducedTree β v) :
    P {x | Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} = 0 ∧
    P {x | Tendsto (jointObservationState D X κ v₀ x) atTop
        (𝓝 (v,propensity D.reducedTree β v))} = 0 := by
  have hn : P {x | Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} = 0 :=
    by
      refine measure_mono_null ?_ (simultaneous_null hs hm)
      exact fun _ hx => ⟨v,hv,he,hx⟩
  refine ⟨hn,measure_mono_null ?_ hn⟩
  intro x hx
  have ht : Tendsto (jointObservationState D X κ v₀ x) atTop
      (𝓝 (v,propensity D.reducedTree β v)) := hx
  exact (continuous_fst.tendsto _).comp ht

/-- On the classification tail, any convergent sample path has its limit
on a selected branch, apart from a single null event. -/
theorem limit_on_branch (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    {n : ℕ} {V p B} (hc : BranchClassification D.reducedTree n V p B) (hb : B ≤ β) :
    ∀ᵐ x ∂P, ∀ v, Tendsto (fun k => retainedValue D X κ v₀ k x) atTop (𝓝 v) →
      ∃ e, p e β = v := by
  filter_upwards [Avoidance.avoids_all hs hm] with x hx
  intro v hv
  obtain ⟨he,hn⟩ := hx v hv
  by_contra h
  obtain ⟨w,hw,hr,_⟩ := (hc.2 β hb).2 v he h
  exact hn ⟨w,hw,hr⟩

end CQL.LowPriority
