module

public import CQL.StochasticCycle.Variation

/-!
# The centered example in the original sufficient statistics

Write the actual active frequencies and valuation products in the
order A, B, C of the printed example. The pathwise conclusion includes
a nonconstant orbit on the affine plane and failure of convergence
of valuations and of the choice profile on all supported menus.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter MeasureTheory Probability
open scoped Topology
universe a i w
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {S : Type i} [Fintype S] [DecidableEq S] {U : ReducedTree S}
  {e : S ≃ Classes} {y : ℕ → Valuation S × Valuation S}

theorem centered_stochastic (hb : (8:ℝ) < β)
    {Ω : Type w} [MeasurableSpace Ω] (K : WithinClassKernel Objective.classOf)
    {R : RewardLaws Objective.Alternatives} {X : Draws Ω Objective.Alternatives Classes}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior Classes} {v₀ : Valuation Classes}
    {M₂ : ℝ} (hs : ObjectiveSampling (Objective.model (3/2) K) R X P β κ v₀)
    (hm : RewardMoments (Objective.model (3/2) K) R M₂) :
    ∀ᵐ x ∂P, let D := Objective.model (3/2) K
      let z := jointObservationState D X κ v₀ x
      let y := TableRelabel.state (Objective.activeEquiv (3/2) K) ∘ z
      GridCycle baseTree β y ∧
      (∃ η : ℝ → Joint, ∃ T > (0:ℝ), IsSufficientTrajectoryOn baseTree β η univ ∧
       Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ range η ⊆ range centeredTable.plane ∧
       subsequentialLimits (jointToSufficient ∘ y) = range η) ∧
      ObservableVariation D.reducedTree β z := by
  filter_upwards [centered_selection hb (centeredTable_relabel K) hs hm] with x hx
  exact ⟨hx.original,hx.plane,hx.variation⟩

end CQL.Cycling.Robust
