module

public import CQL.GenericSelection.Pointwise
public import CQL.Probability.CompetitiveAllLevels

/-!
# Constant competitive payoffs

The unconditional convergence and the finite-exception refinement have
different quantifiers. The exceptional set is defined by the reduced
tree alone and is exactly the one from the correspondence result.
-/

@[expose] public section
noncomputable section
namespace CQL.GenericSelection
open Set Filter MeasureTheory
open scoped Topology
open ThreeClass Avoidance Probability Isolation ThreeArguments
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

theorem convergence (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hc : ConstantCompetitivePayoffs D.reducedTree) :
    ∀ᵐ x ∂P, ∃ v, IsSVE D.reducedTree β v ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (v,propensity D.reducedTree β v)) :=
  h.competitive_all hm hc

theorem stable_convergence (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hc : ConstantCompetitivePayoffs D.reducedTree)
    (hh : Hyperbolic D.reducedTree β) :
    ∀ᵐ x ∂P, ∃ v, IsSVE D.reducedTree β v ∧ jointStable D.reducedTree β v ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (v,propensity D.reducedTree β v)) := by
  filter_upwards [convergence h hm hc,limit_stable h hm hh] with x hx hl
  obtain ⟨v,hv,ht⟩ := hx
  exact ⟨v,hv,(hl v ht.fst_nhds).2,ht⟩

theorem exceptional (D : ObjectiveModel A S) (hc : ConstantCompetitivePayoffs D.reducedTree) :
    let T := D.reducedTree
    let B := ExpTangent.exceptional T
    B.Finite ∧ B ⊆ Ioi 0 ∧ (∀ b : Sensitivity, (b:ℝ) ∈ B ↔ ¬ Hyperbolic T b) ∧
    ∀ b : Sensitivity, (b:ℝ) ∉ B →
      ∀ (κ : Prior S) (v₀ : Valuation S) (X : Draws Ω A S),
      ObjectiveSampling D R X P b κ v₀ → RewardMoments D R M₂ →
      (∀ᵐ x ∂P, ∃ v, IsSVE T b v ∧ jointStable T b v ∧
        Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (v,propensity T b v))) ∧
      ∀ v, IsSVE T b v → (0 < P {x | Tendsto (jointObservationState D X κ v₀ x)
        atTop (𝓝 (v,propensity T b v))} ↔ jointStable T b v) := by
  intro T B
  have ha := (Structure.fixed T).levels
  refine ⟨ha.1,ha.2,exceptional_exact T,?_⟩
  intro b hb κ v₀ X h hm
  have hh : Hyperbolic T b := not_not.mp fun hn => hb ((exceptional_exact T b).mpr hn)
  exact ⟨stable_convergence h hm hc hh,fun v hv => (pointwise h hm hv (hh v hv)).2.2⟩

end CQL.GenericSelection
