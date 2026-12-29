module

public import CQL.MinimumSizes.Bounded
public import CQL.CyclingCorner.Application
public import CQL.Examples.CycleAttainment

/-! # The same five alternatives attain the three bounds -/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open Set Filter MeasureTheory Probability Cycling Cycling.Objective Cycling.Robust
open scoped Topology

open Cycling.Robust.Attainment
universe w

def Exact (D : ObjectiveModel Alternatives Classes) : Prop :=
  Fintype.card D.ActiveClass = 3 ∧ D.availableAlternatives.card = 5 ∧
  D.reducedTree.support.menus.card = 3

theorem uniform_sharp :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧ ∃ c : Sensitivity, 0 < c ∧
      ∀ θ ∈ U, ∀ β ≥ c, ∀ K : WithinClassKernel Objective.classOf,
      let D := problem θ K
      Exact D ∧
      ∀ {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {R : RewardLaws Alternatives} {X : Draws Ω Alternatives Classes}
        {κ : Prior Classes} {v₀ : Valuation Classes} {M₂ : ℝ},
        ObjectiveSampling D R X P β κ v₀ → RewardMoments D R M₂ →
        ∀ᵐ x ∂P, GridSelection θ D.reducedTree (labels θ K) β (jointObservationState D X κ v₀ x) := by
  obtain ⟨U,ho,hp,b,hb,h⟩ := Figure.positive_family.{0,0,w}
  rw [Figure.positive_table] at hp
  refine ⟨U,ho,hp,b,hb,?_⟩
  intro θ hθ β hβ K D
  refine ⟨counts θ K,?_⟩
  intro Ω _ P _ R X κ v₀ M₂ hs hm
  exact ((h θ hθ).2 β hβ).five_arm K hs hm

theorem grid_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : Θ} {β : Sensitivity} {K : WithinClassKernel Objective.classOf}
    {y : Ω → ℕ → Valuation (problem θ K).ActiveClass × Valuation (problem θ K).ActiveClass}
    (h : ∀ᵐ x ∂P, GridSelection θ (problem θ K).reducedTree (labels θ K) β (y x)) :
    P {x | GridCycle (problem θ K).reducedTree β (y x)} = 1 ∧
    ∀ᵐ x ∂P, ¬ ∃ p, Tendsto (y x) atTop (𝓝 p) := by
  constructor
  · rw [← measure_univ (μ := P)]
    apply measure_congr
    filter_upwards [h] with x hx
    exact ⟨fun _ => mem_univ _,fun _ => hx.active⟩
  · filter_upwards [h] with x hx
    rintro ⟨p,hp⟩
    exact cycle_not_point hx.active hp

end CQL.MinimumSizes
