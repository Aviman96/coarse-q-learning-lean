module

public import CQL.MinimumSizes.Example

/-! # Attainment by one physical problem, with all sampling equations -/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open Set Filter MeasureTheory Probability Cycling Cycling.Objective Cycling.Robust
open scoped Topology

open Cycling.Robust.Attainment

theorem sharp :
    ∃ c : Sensitivity, 0 < c ∧ ∀ β ≥ c, ∀ K : WithinClassKernel Objective.classOf,
      let D := problem plus K
      Exact D ∧ RewardMoments D laws (9/4) ∧ ¬ PointConvergent D.reducedTree β ∧
      ∀ κ : Prior Classes, ∀ v₀ : Valuation Classes,
        ∃ X : Draws (Sampling.Space Alternatives) Alternatives Classes,
          let P := Sampling.law Alternatives
          ObjectiveSampling D laws X P β κ v₀ ∧
          (∀ᵐ x ∂P, GridSelection plus D.reducedTree (labels plus K) β
            (jointObservationState D X κ v₀ x)) ∧
          P {x | GridCycle D.reducedTree β (jointObservationState D X κ v₀ x)} = 1 ∧
          ∀ᵐ x ∂P, ¬ ∃ p, Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 p) := by
  obtain ⟨U,_,hp,b,hb,h⟩ := uniform_sharp.{0}
  obtain ⟨c,_,hs⟩ := simultaneous
  refine ⟨max b c,hb.trans_le (le_max_left ..),?_⟩
  intro β hβ K D
  obtain ⟨_,_,_,hm,hn,hs'⟩ := hs β ((le_max_right b c).trans hβ) K
  refine ⟨counts _ _,hm,hn,?_⟩
  intro κ v₀
  obtain ⟨X,hx,_⟩ := hs' κ v₀
  have hc := (h plus hp β ((le_max_left b c).trans hβ) K).2 hx hm
  exact ⟨X,hx,hc,grid_probability (θ := plus) (K := K) hc⟩

end CQL.MinimumSizes
