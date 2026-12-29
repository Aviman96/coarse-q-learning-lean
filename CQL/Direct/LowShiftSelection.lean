module

public import CQL.Direct.LowShiftCounts

/-!
# A common threshold for the low-shift stability and selection conclusions

The shift is fixed first. Enlarging the common branch threshold to
include the end of the exceptional set preserves the same branches,
neighborhoods and positive selection conclusions.
-/

@[expose] public section
noncomputable section
namespace CQL.Direct
open CQL.HighSingleton Set

universe w
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A : Type*} [Fintype A] [DecidableEq A] (D : ObjectiveModel A S)

theorem low_shift_selection (U : ReducedTree D.ActiveClass) (h : Assumptions U)
    {z : ℝ} (hz : z < -payoffRange U / hittingGap U h) (actual : D.reducedTree = shift U z) :
    ∃ V p B, BranchClassification D.reducedTree (hittingFamily U).card V p B ∧
      ∀ β ≥ B, CountsAt D.reducedTree (hittingFamily U).card β ∧
        (∀ e, ObjectiveModel.PositiveSelection.{w} D β (p e β)) ∧
        (∀ v, StableAt D.reducedTree β v → ObjectiveModel.PositiveSelection.{w} D β v) ∧
        ∀ v, IsSVE D.reducedTree β v → ¬ Expanding D.reducedTree β v →
          ObjectiveModel.PositiveSelection.{w} D β v := by
  obtain ⟨V,p,B,hb,hs⟩ := low_shift_capture.{w} D U h hz actual
  obtain ⟨M,hm⟩ := low_shift_counts U h hz
  have hc : BranchClassification D.reducedTree (hittingFamily U).card V p (max B M) :=
    ⟨⟨hb.1.1,hb.1.2.1,fun β hβ => hb.1.2.2 β (le_of_max_le_left hβ)⟩,
      fun β hβ => hb.2 β (le_of_max_le_left hβ)⟩
  refine ⟨V,p,max B M,hc,fun β hβ => ?_⟩
  obtain ⟨he,hv⟩ := hs β (le_of_max_le_left hβ)
  refine ⟨?_,he,fun _ hstable => stable_selection D hstable,hv⟩
  rw [actual]
  exact hm β (le_of_max_le_right hβ)

end CQL.Direct
