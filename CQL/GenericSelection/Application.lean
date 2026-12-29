module

public import CQL.GenericSelection.Parameters
public import CQL.GenericSelection.Variation
public import CQL.GenericSelection.Exceptional
public import CQL.GenericSelection.Test
public import CQL.Examples.CycleAttainmentSampling

/-! # The three-class selection test for each process and for all priors -/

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
open Cycling.Robust.Attainment

theorem physical (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hs : Fintype.card D.ActiveClass = 3) (hh : Hyperbolic D.reducedTree β) :
    let T := D.reducedTree
    ((∀ᵐ x ∂P, ¬ ∃ v, Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)) ↔
      ∀ v, IsSVE T β v → 0 < d T β v → 2 < feedback T β v) ∧
    (∀ v, IsSVE T β v → (0 < P {x | Tendsto (jointObservationState D X κ v₀ x)
      atTop (𝓝 (v,propensity T β v))} ↔ 0 < d T β v ∧ statistic T β v < 0)) :=
  ⟨(no_limit h hm hs hh).trans (test hs hh).2,fun _ hv => (selection h hm hs hh hv).2⟩

/-- The nonvacuous all-prior version uses the standard finite measurable
spaces. The preceding theorem applies to each given process directly. -/
theorem every_prior [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    (hm : RewardMoments D R M₂) (hs : Fintype.card D.ActiveClass = 3)
    (hh : Hyperbolic D.reducedTree β) :
    Test D.reducedTree β ↔
    ∀ κ : Prior S, ∀ v₀ : Valuation S,
      let μ := Sampling.law A
      (∃ X : Draws (Sampling.Space A) A S, ObjectiveSampling D R X μ β κ v₀) ∧
      ∀ X : Draws (Sampling.Space A) A S, ObjectiveSampling D R X μ β κ v₀ →
        ∀ᵐ x ∂μ, ¬ ∃ v, Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v) := by
  obtain ⟨s⟩ := D.reducedTree.support.nonempty_class
  obtain ⟨m,_,hs'⟩ := (D.mem_activeLabels _).mp s.property
  obtain ⟨a,_,_⟩ := Finset.mem_image.mp hs'
  let : Nonempty A := ⟨a⟩
  let : Nonempty S := ⟨s.val⟩
  constructor
  · intro ht κ v₀
    exact ⟨Sampling.exists_sampling D R β κ v₀,fun _ hx => (no_limit hx hm hs hh).mpr ht⟩
  · intro h
    obtain ⟨⟨Y,hy⟩,ha⟩ := h ⟨fun _ => 1,fun _ => one_pos⟩ 0
    exact (no_limit hy hm hs hh).mp (ha Y hy)

end CQL.GenericSelection
