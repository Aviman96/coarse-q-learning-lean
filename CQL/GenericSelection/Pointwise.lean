module

public import CQL.ThreeArguments.Application

/-! # Pointwise selection requires hyperbolicity only of the proposed target -/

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

theorem pointwise (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    {v : Valuation D.ActiveClass} (hv : IsSVE D.reducedTree β v)
    (hh : HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian D.reducedTree β v))) :
    let T := D.reducedTree
    (jointStable T β v ↔ ¬ expanding T β v) ∧
    (0 < P {x | Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} ↔
      jointStable T β v) ∧
    (0 < P {x | Tendsto (jointObservationState D X κ v₀ x) atTop
      (𝓝 (v,propensity T β v))} ↔ jointStable T β v) :=
  ⟨stable_iff_not_expanding hv hh,valuation_selection h hm hv hh,joint_selection h hm hv hh⟩

theorem limit_stable (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hh : Hyperbolic D.reducedTree β) :
    ∀ᵐ x ∂P, ∀ v, Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v) →
      IsSVE D.reducedTree β v ∧ jointStable D.reducedTree β v := by
  filter_upwards [avoids_all h hm] with x hx v hv
  obtain ⟨he,hne⟩ := hx v hv
  exact ⟨he,(stable_iff_not_expanding he (hh v he)).mpr hne⟩

end CQL.GenericSelection
