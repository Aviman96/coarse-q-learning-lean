module

public import CQL.LowPriority.Counts
public import CQL.LowPriority.Avoidance

/-! # Selection and exclusion on the same tail for each fixed priority shift -/

@[expose] public section
noncomputable section
namespace CQL.LowPriority
open Filter MeasureTheory Probability HighSingleton Set
open scoped Topology

universe w
variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- First fix an objective realization, including its shift. The cutoff
is independent of the prior, initial valuations, or sampling space. -/
theorem priority_learning (D : ObjectiveModel A S) (U : ReducedTree D.ActiveClass)
    (h : Assumptions U) {z : ℝ} (hz : z < -payoffRange U / hittingGap U h)
    (ha : D.reducedTree = shift U z) :
    ∃ V p B, BranchClassification D.reducedTree (hittingFamily U).card V p B ∧
      ∀ β ≥ B, CountsAt D.reducedTree (hittingFamily U).card β ∧
        ∀ [MeasurableSpace A] [MeasurableSpace S] {Ω : Type w} [MeasurableSpace Ω]
          {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
          {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ},
          ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
          (∀ v, StableAt D.reducedTree β v →
            0 < P {x | Tendsto (jointObservationState D X κ v₀ x) atTop
              (𝓝 (v,propensity D.reducedTree β v))}) ∧
          (P {x | ∃ v, IsSVE D.reducedTree β v ∧ Expanding D.reducedTree β v ∧
            Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} = 0) ∧
          (∀ᵐ x ∂P, ∀ v, Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v) →
            ∃ e, p e β = v) := by
  obtain ⟨V,p,B,hc,ha'⟩ := ShiftGraph.low_shift_realization.{w} D U h hz ha
  refine ⟨V,p,B,hc,fun β hb => ⟨(ha' β hb).1,?_⟩⟩
  intro _ _ Ω _ R X P _ κ v₀ M₂ hs hm
  exact ⟨fun v hv => (ha' β hb).2 v hv hs hm,simultaneous_null hs hm,
    limit_on_branch hs hm hc hb⟩

end CQL.LowPriority
