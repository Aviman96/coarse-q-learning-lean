module

public import CQL.MinimumSizes.Complete
public import CQL.Dynamics.FrequencyFilter

/-! # Compact orbit closures in their correct domains -/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open Set Filter
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity}

theorem normalized_orbit {v : ℝ → Valuation S} (h : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    closure (v '' Ici 0) ⊆ valuationTrappingBox T (v 0) ∧
    IsCompact (closure (v '' Ici 0)) ∧ IsNormalizedChainSet T β (realTimeLimits v) := by
  have hc := isCompact_valuationTrappingBox T (v 0)
  have he : closure (v '' Ici 0) ⊆ valuationTrappingBox T (v 0) := by
    refine closure_minimal ?_ hc.isClosed
    rintro _ ⟨t,ht,rfl⟩
    have hu : IsNormalizedTrajectoryOn T β v (Icc 0 t) := h.mono Icc_subset_Ici_self
    exact hu.mapsTo_valuationTrappingBox ⟨ht,le_rfl⟩
  exact ⟨he,hc.of_isClosed_subset isClosed_closure he,h.isNormalizedChainSet⟩

theorem joint_orbit {z : ℝ → Valuation S × Valuation S} (h : IsJointTrajectoryOn T β z (Ici 0)) :
    MapsTo (fun t => (z t).1) (Ici 0) (valuationTrappingBox T (z 0).1) ∧
    (∀ s, 0 < sInf ((fun t => (z t).2 s) '' Ici 0)) ∧
    IsCompact (closure (z '' Ici 0)) ∧ closure (z '' Ici 0) ⊆ jointStateDomain S ∧
    IsJointChainSet T β (realTimeLimits z) := by
  obtain ⟨K,hK,hd,hm⟩ := h.compact_containment
  have he : closure (z '' Ici 0) ⊆ K := closure_minimal hm.image_subset hK.isClosed
  refine ⟨?_,h.frequency_sInf_pos,hK.of_isClosed_subset isClosed_closure he,
    he.trans hd,h.isJointChainSet⟩
  intro t ht
  have hu : IsJointTrajectoryOn T β z (Icc 0 t) :=
    ⟨fun _ ha => h.1 ha.1, h.2.mono Icc_subset_Ici_self⟩
  exact hu.mapsTo_valuationTrappingBox ⟨ht,le_rfl⟩

end CQL.MinimumSizes
