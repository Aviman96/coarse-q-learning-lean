module

public import CQL.Math.WindowTracking
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Separation

/-! ## Limits of a continuous, eventually precompact path

Proposition A.5, Appendix lines 328–330 and 379–382. The compact set may
depend on the path, and the hypotheses concern its tail only.
-/

@[expose] public section
open Filter Set Metric
open scoped Topology
namespace CQL
variable {E : Type*} [MetricSpace E] {Z : ℝ → E} {K : Set E}

theorem isClosed_realTimeLimits (Z : ℝ → E) : IsClosed (realTimeLimits Z) := by
  have heq : realTimeLimits Z = {x | ClusterPt x (Filter.map Z atTop)} :=
    Set.ext fun _ => mem_realTimeLimits_iff_mapClusterPt
  rw [heq]
  exact isClosed_setOfPred_clusterPt

theorem realTimeLimits_subset (hK : IsClosed K) (he : ∀ᶠ t in atTop, Z t ∈ K) :
    realTimeLimits Z ⊆ K := by
  rintro p ⟨t,ht,hp⟩
  exact hK.mem_of_tendsto hp (ht.eventually he)

theorem realTimeLimits_nonempty (hK : IsCompact K) (he : ∀ᶠ t in atTop, Z t ∈ K) :
    (realTimeLimits Z).Nonempty := by
  obtain ⟨p,_,hp⟩ := hK.exists_mapClusterPt_of_frequently he.frequently
  exact ⟨p,mem_realTimeLimits_iff_mapClusterPt.mpr hp⟩

theorem isCompact_realTimeLimits (hK : IsCompact K) (he : ∀ᶠ t in atTop, Z t ∈ K) :
    IsCompact (realTimeLimits Z) :=
  hK.of_isClosed_subset (isClosed_realTimeLimits Z) (realTimeLimits_subset hK.isClosed he)

theorem tendsto_nhdsSet_realTimeLimits (hK : IsCompact K) (he : ∀ᶠ t in atTop, Z t ∈ K) :
    Tendsto Z atTop (𝓝ˢ (realTimeLimits Z)) :=
  hK.tendsto_nhdsSet_of_mapClusterPt he (fun _ _ h => mem_realTimeLimits_iff_mapClusterPt.mpr h)

theorem eventually_near_realTimeLimits (hK : IsCompact K) (he : ∀ᶠ t in atTop, Z t ∈ K)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in atTop, ∃ p ∈ realTimeLimits Z, dist (Z t) p < δ := by
  have h := (tendsto_nhdsSet_realTimeLimits hK he).eventually
    (thickening_mem_nhdsSet (realTimeLimits Z) hδ)
  exact h.mono fun _ ht => mem_thickening_iff.mp ht

theorem isConnected_realTimeLimits (hK : IsCompact K) (he : ∀ᶠ t in atTop, Z t ∈ K)
    (hZ : ContinuousOn Z (Ici 0)) : IsConnected (realTimeLimits Z) := by
  refine ⟨realTimeLimits_nonempty hK he,
    (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_realTimeLimits Z)).mpr ?_⟩
  intro u v hu hv hcov huv
  obtain ⟨U,V,hU,hV,huU,hvV,hdis⟩ := normal_separation hu hv huv
  have hUnion : realTimeLimits Z ⊆ U ∪ V := hcov.trans (union_subset_union huU hvV)
  obtain ⟨a,ha⟩ := eventually_atTop.mp <| (tendsto_nhdsSet_realTimeLimits hK he).eventually
    ((hU.union hV).mem_nhdsSet.mpr hUnion)
  let b := max a 0
  have cover : Z '' Ici b ⊆ U ∪ V := by
    rintro _ ⟨t,ht,rfl⟩
    exact ha t ((le_max_left _ _).trans ht)
  have connected : IsPreconnected (Z '' Ici b) :=
    isPreconnected_Ici.image Z (hZ.mono (Ici_subset_Ici.mpr (le_max_right _ _)))
  have subsetTail : realTimeLimits Z ⊆ closure (Z '' Ici b) := by
    apply realTimeLimits_subset isClosed_closure
    filter_upwards [eventually_ge_atTop b] with t ht
    exact subset_closure ⟨t,ht,rfl⟩
  have oneSide := isPreconnected_iff_subset_of_disjoint.mp connected U V hU hV cover (by simp [hdis.inter_eq])
  rcases oneSide with h | h
  · left
    have hout : closure (Z '' Ici b) ⊆ Vᶜ :=
      closure_minimal (h.trans (Set.disjoint_left.mp hdis)) hV.isClosed_compl
    intro p hp
    exact (hcov hp).resolve_right (fun hvp => hout (subsetTail hp) (hvV hvp))
  · right
    have hout : closure (Z '' Ici b) ⊆ Uᶜ :=
      closure_minimal (h.trans (Set.disjoint_left.mp hdis.symm)) hU.isClosed_compl
    intro p hp
    exact (hcov hp).resolve_left (fun hup => hout (subsetTail hp) (huU hup))

end CQL
