module

public import CQL.Dynamics.FourAlternatives
public import CQL.Examples.CyclingObjective

/-! Corollary C.5, last sentence, physical p. 69. Each single-row deletion
from the physical cycling construction has at most four surviving alternatives. -/

@[expose] public section
noncomputable section

namespace CQL.Cycling.Objective

/-- Applies to the literal half-mass renormalizations, and also to any physical
probabilities carried by the same two surviving rows. All five labels may remain
in the ambient type until the ordinary objective reduction selects the active classes. -/
theorem deletion_pointConvergent (D : ObjectiveModel Alternatives Classes) (β : Sensitivity)
    (support : (∀ ψ, 0 < D.mass ψ → ψ = physicalBC ∨ ψ = physicalC) ∨
      (∀ ψ, 0 < D.mass ψ → ψ = physicalAB ∨ ψ = physicalC) ∨
      (∀ ψ, 0 < D.mass ψ → ψ = physicalAB ∨ ψ = physicalBC)) : PointConvergent D.reducedTree β := by
  have two (u v : PhysicalMenu Alternatives) (hc : (u.val ∪ v.val).card ≤ 4)
      (rows : ∀ ψ, 0 < D.mass ψ → ψ = u ∨ ψ = v) : PointConvergent D.reducedTree β := by
    apply D.pointConvergent_of_four_supported (u.val ∪ v.val) hc _ β
    intro ψ hp
    rcases rows ψ hp with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  rcases support with h | h | h
  · exact two physicalBC physicalC (by decide) h
  · exact two physicalAB physicalC (by decide) h
  · exact two physicalAB physicalBC (by decide) h

end CQL.Cycling.Objective
