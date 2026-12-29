module

public import CQL.Avoidance.Avoidance
public import CQL.Dynamics.ThreeIndex

/-! # The trace and determinant select the physical limits, with arbitrary finite prior -/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter ThreeClass Avoidance MeasureTheory ProbabilityTheory Probability
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)

include h hm

theorem selection (hs : Fintype.card D.ActiveClass = 3) (hh : Hyperbolic D.reducedTree β)
    {v : Valuation D.ActiveClass} (hv : IsSVE D.reducedTree β v) :
    let T := D.reducedTree
    let pass := 0 < d T β v ∧ statistic T β v < 0
    (0 < P {x | Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} ↔ pass) ∧
    (0 < P {x | Tendsto (jointObservationState D X κ v₀ x) atTop
      (𝓝 (v,propensity T β v))} ↔ pass) := by
  have ha := (classification D.reducedTree β hs hh v hv).2.1
  exact ⟨(valuation_selection h hm hv (hh v hv)).trans ha,
    (joint_selection h hm hv (hh v hv)).trans ha⟩

theorem limits (hs : Fintype.card D.ActiveClass = 3) (hh : Hyperbolic D.reducedTree β) :
    ∀ᵐ x ∂P, ∀ v, Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v) →
      IsSVE D.reducedTree β v ∧ 0 < d D.reducedTree β v ∧ statistic D.reducedTree β v < 0 := by
  filter_upwards [avoids_all h hm] with x hx v hv
  obtain ⟨he,hne⟩ := hx v hv
  exact ⟨he,(classification D.reducedTree β hs hh v he).2.1.mp
    ((stable_iff_not_expanding he (hh v he)).mpr hne)⟩

end CQL.ThreeArguments
