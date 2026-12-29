module

public import CQL.Critical.Transfer
public import CQL.Folds.GenericFolds

/-!
# Generic separation in the equilibrium graph

December 24, lines 551–555 and 2777–2784. In both regimes one
generic set works simultaneously for the analytic charts, all
singular points, and the absence of shared critical values under
connected competition. No connectedness premise is imposed on the
other conclusions.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds CQL.Regularity Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {i j : S}

def DistinctLevels (T : ReducedTree S) : Prop :=
  ∀ (β : Sensitivity) (v w : Valuation S), IsSVE T β v → ¬RegularAt T β v →
    IsSVE T β w → ¬RegularAt T β w → v = w

theorem distinct_levels {T : ReducedTree S} (h : Separated (equation T)) :
    DistinctLevels T := by
  intro β v w hv hn hw hm
  have hd : stateDet (equation T) (v,(β:ℝ)) = 0 := by
    by_contra he
    exact hn ((state_regular T β v).mp he)
  have he : stateDet (equation T) (w,(β:ℝ)) = 0 := by
    by_contra he
    exact hm ((state_regular T β w).mp he)
  exact congrArg Prod.fst (h _ _ ((equation_iff T β v).mpr hv) hd
    ((equation_iff T β w).mpr hw) he rfl)

def GenericGraph (T : ReducedTree S) : Prop :=
  MorseGraph T ∧ (HighSingleton.Connected T → DistinctLevels T)

theorem fixed_graph (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, GenericGraph ⟨H,table m π⟩ := by
  by_cases hc : GraphConnected H
  · refine ⟨fixed m ∩ sectionSet m,inter_mem (fixed_residual m) (section_residual hc m),
      ?_,fun _ h => ⟨Good.morse h.1,fun _ => distinct_levels h.2⟩⟩
    rw [compl_inter]
    exact measure_union_null (ae_iff.mp (fixed_ae m volume))
      (ae_iff.mp (section_ae hc m volume))
  obtain ⟨U,hu,hv,hh⟩ := fixed_folds m
  exact ⟨U,hu,hv,fun π h => ⟨hh π h,fun h' =>
    (hc ((connected_iff _).mpr h')).elim⟩⟩

theorem joint_graph (H : MenuSupport S) :
    Generically (fun p : Parameters H => GenericGraph ⟨H,p⟩) := by
  by_cases hc : GraphConnected H
  · obtain ⟨ω,hω⟩ := H.support_ne
    let base : Menu H := ⟨ω,hω⟩
    refine ⟨goodSet H ∩ separatedSet H,inter_mem (good_residual H) (separated_residual hc),
      ⟨base,?_⟩,fun _ h => ⟨Good.morse h.1,fun _ => distinct_levels h.2⟩⟩
    rw [compl_inter,image_union]
    exact measure_union_null (good_null H base) (separated_null hc base)
  obtain ⟨U,hu,hv,hh⟩ := joint_folds H
  exact ⟨U,hu,hv,fun p h => ⟨hh p h,fun h' =>
    (hc ((connected_iff _).mpr h')).elim⟩⟩

end CQL.Critical
