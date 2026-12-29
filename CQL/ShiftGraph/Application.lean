module

public import CQL.ShiftGraph.StableCount
public import CQL.Direct.LowShiftSelection

/-!
# Low shifts and the generic minimum folds

December 24, Theorem D.11. The fixed-shift classification has no
genericity proviso. The separate common shift tail is obtained for
each fixed menu distribution on a comeager full-measure family of
all incidence payoffs.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.Folds CQL.Critical CQL.HighSingleton CQL.ExpTangent CQL.Degree CQL.Ends CQL.Tail
open CQL.Regularity Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {A B D : Sensitivity} {n : ℕ}

theorem generic_components (m : PositiveSimplex (Menu H)) (hc : GraphConnected H) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, ∀ h : Assumptions ⟨H,table m π⟩,
        ∃ Z : ℝ, Z ≤ 0 ∧ ∀ z < Z, Assigned ⟨H,table m π⟩ h z := by
  obtain ⟨U,hu,hv,hh⟩ := generic_shifts m hc
  refine ⟨U,hu,hv,?_⟩
  intro π hp h
  obtain ⟨Z,hZ,hg⟩ := hh π hp
  let R : ReducedTree S := ⟨H,table m π⟩
  refine ⟨min Z (-payoffRange R / hittingGap R h),(min_le_left _ _).trans hZ,?_⟩
  intro z hz
  exact assign h (lt_min_iff.mp hz).2 (hg z (lt_min_iff.mp hz).1)

theorem low_shifts (h : Assumptions T) :
    (∀ z < -payoffRange T / hittingGap T h,
      ∃ V p B, BranchClassification (shift T z) (hittingFamily T).card V p B ∧
        ∀ β ≥ B, CountsAt (shift T z) (hittingFamily T).card β) ∧
    (∀ m : PositiveSimplex (Menu T.support),
      ∃ U ∈ _root_.residual (Incidence T.support → ℝ), volume Uᶜ = 0 ∧
        ∀ π ∈ U, ∀ a : Assumptions ⟨T.support,table m π⟩,
          ∃ Z : ℝ, Z ≤ 0 ∧ ∀ z < Z, Assigned ⟨T.support,table m π⟩ a z) := by
  refine ⟨?_,fun m => generic_components m ((connected_iff T).mpr h.connected)⟩
  intro z hz
  obtain ⟨V,p,B,hb⟩ := low_shift_classification T h hz
  obtain ⟨M,hm⟩ := Direct.low_shift_counts T h hz
  refine ⟨V,p,max B M,⟨⟨hb.1.1,hb.1.2.1,?_⟩,?_⟩,?_⟩
  · exact fun β hβ => hb.1.2.2 β (le_of_max_le_left hβ)
  · exact fun β hβ => hb.2 β (le_of_max_le_left hβ)
  · exact fun β hβ => hm β (le_of_max_le_right hβ)

universe w
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem low_shift_realization (P : ObjectiveModel X S) (R : ReducedTree P.ActiveClass)
    (h : Assumptions R) {z : ℝ} (hz : z < -payoffRange R / hittingGap R h)
    (he : P.reducedTree = shift R z) :
    ∃ V p B, BranchClassification P.reducedTree (hittingFamily R).card V p B ∧
      ∀ β ≥ B, CountsAt P.reducedTree (hittingFamily R).card β ∧
        ∀ v, StableAt P.reducedTree β v → ObjectiveModel.PositiveSelection.{w} P β v := by
  obtain ⟨V,p,B,hb,hp⟩ := Direct.low_shift_selection.{w} P R h hz he
  exact ⟨V,p,B,hb,fun β hβ => ⟨(hp β hβ).1,(hp β hβ).2.2.1⟩⟩

end CQL.ShiftGraph
