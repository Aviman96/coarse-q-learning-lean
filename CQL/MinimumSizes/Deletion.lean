module

public import CQL.MinimumSizes.Bounded
public import CQL.Examples.CyclingDeletions

/-!
# Removing a physical row of Figure 4

Allow arbitrary positive masses on the remaining rows, or only one
remaining row. The original three labels can remain in the ambient
space when fewer than three are active.
-/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open Set Filter MeasureTheory Probability Cycling Cycling.Objective Cycling.Robust
open scoped Topology

def Deleted (D : ObjectiveModel Alternatives Classes) : Prop :=
  (∀ ψ, 0 < D.mass ψ → ψ = physicalBC ∨ ψ = physicalC) ∨
  (∀ ψ, 0 < D.mass ψ → ψ = physicalAB ∨ ψ = physicalC) ∨
  (∀ ψ, 0 < D.mass ψ → ψ = physicalAB ∨ ψ = physicalBC)

theorem deletion_size {D : ObjectiveModel Alternatives Classes} (h : Deleted D) :
    D.availableAlternatives.card ≤ 4 := by
  have two (u v : PhysicalMenu Alternatives) (hc : (u.val ∪ v.val).card ≤ 4)
      (rows : ∀ ψ, 0 < D.mass ψ → ψ = u ∨ ψ = v) :
      D.availableAlternatives.card ≤ 4 := by
    refine le_trans (Finset.card_le_card ?_) hc
    intro a ha
    obtain ⟨ψ,hψ,hp⟩ := (D.mem_availableAlternatives a).mp ha
    rcases rows ψ hψ with rfl | rfl
    · exact Finset.mem_union_left _ hp
    · exact Finset.mem_union_right _ hp
  rcases h with h | h | h
  · exact two physicalBC physicalC (by decide) h
  · exact two physicalAB physicalC (by decide) h
  · exact two physicalAB physicalBC (by decide) h

theorem deletion {Ω : Type*} [MeasurableSpace Ω] {D : ObjectiveModel Alternatives Classes}
    {X : Draws Ω Alternatives Classes} {R : RewardLaws Alternatives}
    {P : Measure Ω} [IsProbabilityMeasure P] {κ : Prior Classes} {v₀ : Valuation Classes}
    {M₂ : ℝ} {β : Sensitivity} (hd : Deleted D)
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    PointConvergent D.reducedTree β ∧
    ∀ᵐ x ∂P, ∃ p, IsSVE D.reducedTree β p ∧
      Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (p,propensity D.reducedTree β p)) :=
  ⟨deletion_pointConvergent D β hd,convergence_below h hm (Or.inr (Or.inl (deletion_size hd)))⟩

end CQL.MinimumSizes
