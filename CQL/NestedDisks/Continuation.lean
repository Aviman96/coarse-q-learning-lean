module

public import CQL.NestedDisks.Limit
public import CQL.NestedDisks.Order

/-!
# Continuation past a periodic inner boundary

December 24, E.6, lines 5833–5847. The following implication is independent
of a source assumption. An accumulating sequence with a periodic boundary
forces the actual section return map to be the identity locally. An open
connected set filled with regular cycles then meets the original family
and contains a cycle strictly inside the limiting one.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks
open Set Filter AnalyticFlow PeriodRegion
open scoped Topology

variable {D : Set Plane} {F : Plane → Plane} {A : ℕ → Cycle D F}
  {B : Cycle D F} {x : Plane}

theorem BoundaryLimit.near (h : BoundaryLimit A) (hx : x ∈ rim A)
    {Q : Plane → Prop} (hq : ∀ᶠ y in 𝓝 x, Q y) :
    ∀ᶠ n in atTop, ∃ y ∈ (A n).orbit, Q y := by
  obtain ⟨ε,he,hh⟩ := Metric.eventually_nhds_iff.mp hq
  filter_upwards [h.estimates ε he] with n hn
  obtain ⟨y,hy,hxy⟩ := hn.2 x hx
  exact ⟨y,hy,hh ((dist_comm _ _).trans_lt hxy)⟩

variable (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
include hD hF

theorem return_identity (h : BoundaryLimit A) (he : rim A = B.orbit)
    (hn : ¬ ∀ᶠ n in atTop, (A n).orbit = B.orbit) :
    ∀ᶠ r in 𝓝 B.sec.u, B.sec.P r = r := by
  rcases isolated_zero B.sec.alternative with hi | hi
  · exact hi
  exfalso
  apply hn
  have hx : B.γ 0 ∈ rim A := he.symm ▸ (show B.γ 0 ∈ B.orbit from mem_range_self 0)
  have hh := B.sec.meet hD hF B.entire (mem_range_self 0) (B.sec.single hD hF B.entire hi)
  filter_upwards [h.near hx hh] with n hn'
  obtain ⟨y,hy,t,r,hr,ht⟩ := hn'
  exact coincide hF (A n).entire B.entire hy ((B.entire.same_orbit hF ht).mpr
    (hr (transfer hF ht ((A n).moving hF hy).1)))

private theorem regular_cycles
    (hi : ∀ᶠ r in 𝓝 B.sec.u, B.sec.P r = r) :
    ∃ V, IsOpen V ∧ IsConnected V ∧ B.orbit ⊆ V ∧ V ⊆ D ∧
      ∀ x ∈ V, ∃ C : Cycle D F, x ∈ C.orbit ∧ C.orbit ⊆ V := by
  let W := interior (returning D F) ∩ interior {x | F x ≠ 0}
  let V := connectedComponentIn W (B.γ 0)
  have hsub : V ⊆ W := connectedComponentIn_subset _ _
  have regular (C : Cycle D F) : C.orbit ⊆ interior {x | F x ≠ 0} := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr
      ((hF z (C.entire.mem hz)).continuousAt.eventually
        (isClosed_singleton.isOpen_compl.eventually_mem (C.moving hF hz).2))
  have hr : B.orbit ⊆ interior (returning D F) := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [B.sec.meet hD hF B.entire hz (B.sec.returns.and hi)] with w hw
    obtain ⟨t,r,⟨hr,he⟩,ht⟩ := hw
    exact transfer hF (backwards ht) ⟨_,hr.2.1,by simpa only [he] using hr.2.2.2.1⟩
  have hB := subset_inter hr (regular B)
  have hb : B.γ 0 ∈ W := hB (mem_range_self 0)
  have hd : W ⊆ D := by
    intro z hz
    obtain ⟨_,_,h⟩ := interior_subset hz.1
    exact h.start
  refine ⟨V,(isOpen_interior.inter isOpen_interior).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hb,
    B.orbit_connected.isPreconnected.subset_connectedComponentIn (mem_range_self 0) hB,
    hsub.trans hd,?_⟩
  intro z hz
  obtain ⟨γ,hg,hz',_,p,hp,hper⟩ := periodic_extension hD hF (interior_subset (hsub hz).1)
  have hn : ∃ t s, γ t ≠ γ s := by
    by_contra! hconst
    have hc : γ = fun _ => γ 0 := funext (fun t => hconst t 0)
    have h₀ : HasDerivAt γ 0 0 := hc.symm ▸ hasDerivAt_const _ _
    have hzero := (hg.derivative 0).unique h₀
    rw [hz'] at hzero
    exact (interior_subset (hsub hz).2) hzero
  let C := Cycle.ofPeriodic hD hF hg hp hper hn
  have hm : z ∈ C.orbit := ⟨0,hz'⟩
  have hC : C.orbit ⊆ W := by
    refine subset_inter ?_ (regular C)
    rintro _ ⟨s,rfl⟩
    have hh := hg.segment 0 s
    rw [hz'] at hh
    exact (returning_saturated hF).interior hD hF hh (hsub hz).1
  refine ⟨C,hm,?_⟩
  change C.orbit ⊆ connectedComponentIn W (B.γ 0)
  rw [connectedComponentIn_eq hz]
  exact C.orbit_connected.isPreconnected.subset_connectedComponentIn hm hC

/-- The extension is open, connected and covered by entire nonstationary
cycles. It contains the tail of the family and a new strictly inner orbit. -/
theorem continue_inward (hd : Antitone fun n => (A n).disk)
    (h : BoundaryLimit A) (he : rim A = B.orbit)
    (hn : ¬ ∀ᶠ n in atTop, (A n).orbit = B.orbit) :
    ∃ V, IsOpen V ∧ IsConnected V ∧ B.orbit ⊆ V ∧ V ⊆ D ∧
      (∀ x ∈ V, ∃ C : Cycle D F, x ∈ C.orbit ∧ C.orbit ⊆ V) ∧
      (∀ᶠ n in atTop, (A n).orbit ⊆ V) ∧
      ∃ C : Cycle D F, C.orbit ⊆ V ∧ C.disk ⊆ B.inner ∧
        ∀ n, C.disk ⊆ (A n).inner := by
  obtain ⟨V,hv,hc,hB,hs,hcy⟩ := regular_cycles hD hF (return_identity hD hF h he hn)
  have hsub : rim A ⊆ V := he ▸ hB
  refine ⟨V,hv,hc,hB,hs,hcy,?_,?_⟩
  · filter_upwards [frontier_subset_eventually hd (fun n => (A n).compact) hv hsub] with n hh
    rwa [(A n).boundary hD hF] at hh
  obtain ⟨y,hy,hi⟩ := B.sec.inner_near (hv.mem_nhds (hB (mem_range_self 0)))
  obtain ⟨C,hy',hc'⟩ := hcy y hy
  have hC := C.inside_of_meet B hD hF hy' hi
  refine ⟨C,hc',hC,?_⟩
  intro n
  have hb : B.orbit ⊆ (A n).disk := by
    rw [← he]
    exact (isClosed_iInter fun i => (A i).compact.isClosed).frontier_subset.trans
      (iInter_subset _ n)
  apply hC.trans
  rw [← B.interior_disk hD hF,← (A n).interior_disk hD hF]
  exact interior_mono (B.disk_subset (A n) hD hF hb)

end CQL.NestedDisks
