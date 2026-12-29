module

public import CQL.MinimumSizes.Attainment
public import CQL.MinimumSizes.Deletion
public import CQL.MinimumSizes.Patterns

/-!
# Sharp lower bounds under harmonic learning

The comparison uses the product order on the three physical counts.
One fixed objective model attains the least triple. Its single
sensitivity cutoff works for every prior and initial valuation.
-/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open Set Filter MeasureTheory Probability Cycling Cycling.Objective Cycling.Robust
open scoped Topology

open Cycling.Robust.Attainment

def sizes {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    (D : ObjectiveModel A S) : ℕ × ℕ × ℕ :=
  (Fintype.card D.ActiveClass,D.availableAlternatives.card,D.reducedTree.support.menus.card)

def witness : ObjectiveModel Alternatives Classes :=
  problem plus (uniformKernel Objective.classOf)

theorem sizes_witness : sizes witness = (3,5,3) := by
  obtain ⟨a,b,c⟩ : Exact witness := counts _ _
  exact Prod.ext a (Prod.ext b c)

theorem least {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hc : 0 < P {x | GridCycle D.reducedTree β (jointObservationState D X κ v₀ x)}) :
    sizes witness ≤ sizes D := by
  rw [sizes_witness]
  exact lower_harmonic h hm hc

theorem attained :
    sizes witness = (3,5,3) ∧ ∃ c : Sensitivity, 0 < c ∧ ∀ β ≥ c,
      RewardMoments witness laws (9/4) ∧ ¬ PointConvergent witness.reducedTree β ∧
      ∀ κ : Prior Classes, ∀ v₀ : Valuation Classes,
        ∃ X : Draws (Sampling.Space Alternatives) Alternatives Classes,
          let P := Sampling.law Alternatives
          ObjectiveSampling witness laws X P β κ v₀ ∧
          P {x | GridCycle witness.reducedTree β (jointObservationState witness X κ v₀ x)} = 1 := by
  obtain ⟨b,hb,h⟩ := sharp
  refine ⟨sizes_witness,b,hb,?_⟩
  intro β hβ
  obtain ⟨_,hm,hn,hs⟩ := h β hβ (uniformKernel Objective.classOf)
  refine ⟨hm,hn,?_⟩
  intro κ v₀
  obtain ⟨X,hx,_,hc,_⟩ := hs κ v₀
  exact ⟨X,hx,hc⟩

end CQL.MinimumSizes
