module

public import CQL.Welfare.Accumulation
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Measurability of the exact limit-set event

A countable basis suffices. For the upper inclusion use basis elements
with compact neighborhoods disjoint from the proposed limit set. This
works even on exceptional paths without a compact containment bound.
-/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {K : Set X}

theorem exact_iff (hk : IsClosed K) (z : ℕ → X) :
    subsequentialLimits z = K ↔ ∀ U : countableBasis X,
      ((K ∩ U.val).Nonempty → ∃ᶠ n in atTop, z n ∈ U.val) ∧
      ((∃ V : Set X, IsCompact V ∧ U.val ⊆ V ∧ V ⊆ Kᶜ) → ¬ ∃ᶠ n in atTop, z n ∈ U.val) := by
  constructor
  · intro he U
    constructor
    · rintro ⟨p,hp,hU⟩
      rw [← he] at hp
      exact mapClusterPt_iff_frequently.mp
        (mem_subsequentialLimits_iff_mapClusterPt.mp hp) _
        ((isOpen_of_mem_countableBasis U.property).mem_nhds hU)
    · rintro ⟨V,hv,hu,hd⟩ hh
      obtain ⟨p,hp,hc⟩ := hv.exists_mapClusterPt_of_frequently
        (f := z) (hh.mono fun _ hy => hu hy)
      exact hd hp (he ▸ mem_subsequentialLimits_iff_mapClusterPt.mpr hc)
  · intro hh
    apply Subset.antisymm
    · intro p hp
      by_contra hn
      obtain ⟨V,hv,hm,hd⟩ := exists_compact_subset hk.isOpen_compl (show p ∈ Kᶜ from hn)
      obtain ⟨U,hu,hpU,hs⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
        (mem_interior_iff_mem_nhds.mp hm)
      exact (hh ⟨U,hu⟩).2 ⟨V,hv,hs,hd⟩ (mapClusterPt_iff_frequently.mp
        (mem_subsequentialLimits_iff_mapClusterPt.mp hp) U
          ((isOpen_of_mem_countableBasis hu).mem_nhds hpU))
    · intro p hp
      apply mem_subsequentialLimits_iff_mapClusterPt.mpr
      apply mapClusterPt_iff_frequently.mpr
      intro A ha
      obtain ⟨U,hu,hm,hs⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp ha
      exact ((hh ⟨U,hu⟩).1 ⟨p,hp,hm⟩).mono fun _ hz => hs hz

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω]

theorem measurable_exact (hk : IsClosed K) {z : Ω → ℕ → X}
    (hz : ∀ n, Measurable fun x => z x n) :
    MeasurableSet {x | subsequentialLimits (z x) = K} := by
  simp only [exact_iff hk]
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun U => ?_
  have hm : MeasurableSet {x | ∃ᶠ n in atTop, z x n ∈ U.val} := by
    simp only [frequently_atTop,ofPred_forall,ofPred_exists,ofPred_and]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
      (MeasurableSet.const _).inter ((hz m) (isOpen_of_mem_countableBasis U.property).measurableSet)
  rw [ofPred_and]
  exact (show MeasurableSet {x | (K ∩ U.val).Nonempty → ∃ᶠ n in atTop, z x n ∈ U.val} by
    rw [ofPred_forall]; exact MeasurableSet.iInter fun _ => hm).inter (by
      rw [ofPred_forall]; exact MeasurableSet.iInter fun _ => hm.compl)

end CQL.Capture
