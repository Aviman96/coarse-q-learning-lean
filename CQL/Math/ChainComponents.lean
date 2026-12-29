module

public import CQL.Math.ChainInternalRecurrence
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith

/-!
# Connected components of the recurrent set

December 24, Appendix C, pp. 72–74. On a compact positively invariant
set, the connected component through each recurrent point is a compact
equality-invariant internally chain transitive set. Work first with a
clopen neighborhood in the recurrent set, then move its chain nodes
into the component.
-/

@[expose] public section
open Set Filter Metric
open scoped Topology
namespace CQL

variable {E : Type*} [MetricSpace E] {Ψ : ℝ → E → E} {D K : Set E} {p q : E}

/-- A connected set of internally recurrent points is internally chain
transitive. Changing the last jump of a return reaches any nearby point. -/
theorem internallyChainTransitive_of_recurrent (hK : IsPreconnected K)
    (hrec : ∀ x ∈ K, ChainRecurrentIn Ψ K x) :
    InternallyChainTransitive Ψ K := by
  intro p hp q hq ε hε T hT
  have hh : 0 < ε/2 := by linarith
  refine hK.induction₂' (InternalChain Ψ K ε (Ici T)) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) hp hq
  intro x hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hh)]
    with y hy hxy
  change dist y x < ε/2 at hxy
  exact ⟨((hrec x hx).2 _ hh T hT).move_endpoint hy (by rw [dist_comm]; linarith),
    ((hrec y hy).2 _ hh T hT).move_endpoint hx (by linarith)⟩

/-- Inside a compact set, find a union of components close to the given
component, separated by a positive distance from its relative complement. -/
private theorem component_neighborhood (hK : IsCompact K) (hp : p ∈ K)
    {r : ℝ} (hr : 0 < r) :
    ∃ V ⊆ K, p ∈ V ∧ (∀ x ∈ V, connectedComponentIn K x ⊆ V) ∧
      (∀ x ∈ V, ∃ y ∈ connectedComponentIn K p, dist x y < r) ∧
      ∃ δ > (0:ℝ), ∀ x ∈ V, ∀ y ∈ K, dist x y < δ → y ∈ V := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let u : K := ⟨p, hp⟩
  let N := {s : Set K // IsClopen s ∧ u ∈ s}
  have : Nonempty N := ⟨⟨univ, isClopen_univ, mem_univ u⟩⟩
  have hdir : Directed (· ⊇ ·) (fun s : N => s.val) := by
    rintro ⟨s, hs, hu⟩ ⟨t, ht, hv⟩
    exact ⟨⟨s ∩ t, hs.inter ht, hu, hv⟩, inter_subset_left, inter_subset_right⟩
  have hnhds : thickening r (connectedComponent u) ∈ 𝓝ˢ (⋂ s : N, s.val) := by
    rw [← connectedComponent_eq_iInter_isClopen u]
    exact thickening_mem_nhdsSet _ hr
  obtain ⟨⟨A, hA, hu⟩, hsub⟩ := exists_subset_nhds_of_compactSpace hdir (fun s => s.2.1.1) hnhds
  obtain ⟨δ, hδ, hstay⟩ := hA.isClosed.isCompact.exists_thickening_subset_open hA.isOpen Subset.rfl
  refine ⟨Subtype.val '' A, ?_, ⟨u, hu, rfl⟩, ?_, ?_, δ, hδ, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro _ ⟨x, hx, rfl⟩
    rw [connectedComponentIn_eq_image x.property]
    exact image_mono (hA.connectedComponent_subset hx)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp (hsub hx)
    rw [connectedComponentIn_eq_image hp]
    exact ⟨y, mem_image_of_mem _ hy, hxy⟩
  · rintro _ ⟨x, hx, rfl⟩ y hy hxy
    rw [dist_comm] at hxy
    exact ⟨⟨y, hy⟩, hstay (mem_thickening_iff.mpr ⟨x, hx, hxy⟩), rfl⟩

/-- No orbit segment or sufficiently small jump can leave the neighborhood. -/
private theorem restrict_chain {V : Set E} {T r δ : ℝ}
    (hc : InternalChain Ψ K r (Icc T (2*T)) p q)
    (hT : 0 < T) (hr : r ≤ δ) (hp : p ∈ V)
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) V V)
    (hstay : ∀ x ∈ V, ∀ y ∈ K, dist x y < δ → y ∈ V) :
    InternalChain Ψ V r (Icc T (2*T)) p q := by
  obtain ⟨n, hn, w, d, h0, hlast, hw, hd⟩ := hc
  have hw' (i : ℕ) (hi : i ≤ n) : w i ∈ V := by
    induction i with
    | zero => rwa [h0]
    | succ i ih =>
      obtain ⟨ht, _, hjump⟩ := hd i hi
      have hm := hmap _ (hT.le.trans ht.1) (ih (Nat.le_of_succ_le hi))
      exact hstay _ hm _ (hw _ hi) (hjump.trans_le hr)
  exact ⟨n, hn, w, d, h0, hlast, hw', fun i hi =>
    ⟨(hd i hi).1, fun t ht => hmap t ht.1 (hw' i hi.le), (hd i hi).2.2⟩⟩

/-- The connected component in the recurrent set is itself a compact
invariant chain set. No connectedness assumption on the full recurrent
set is needed. -/
theorem ChainRecurrentIn.component_properties (hp : ChainRecurrentIn Ψ D p)
    (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (hzero : ∀ x ∈ D, Ψ 0 x = x) :
    let C := connectedComponentIn {x | ChainRecurrentIn Ψ D x} p
    IsCompact C ∧ IsConnected C ∧ (∀ t ≥ 0, Ψ t '' C = C) ∧ InternallyChainTransitive Ψ C := by
  let R := {x | ChainRecurrentIn Ψ D x}
  let C := connectedComponentIn R p
  have hR : IsCompact R := isCompact_chainRecurrentIn hD hΨ hmap hadd
  have hpR : p ∈ R := hp
  have hCR : C ⊆ R := connectedComponentIn_subset R p
  have inv (V : Set E) (hv : V ⊆ R) (hs : ∀ x ∈ V, connectedComponentIn R x ⊆ V)
      (t : ℝ) (ht : 0 ≤ t) : Ψ t '' V = V := by
    have piece (x : E) (hx : x ∈ V) : ∃ K : Set E, x ∈ K ∧ K ⊆ V ∧ Ψ t '' K = K := by
      obtain ⟨K, hxK, _, hconn, hsub, heq⟩ :=
        ChainRecurrentIn.exists_compact_connected_invariant (hv hx) hD hΨ hmap hadd hzero
      exact ⟨K, hxK, (hconn.2.subset_connectedComponentIn hxK hsub).trans (hs x hx), heq t ht⟩
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨K, hxK, hsub, heq⟩ := piece x hx
      apply hsub
      rw [← heq]
      exact mem_image_of_mem _ hxK
    · intro x hx
      obtain ⟨K, hxK, hsub, heq⟩ := piece x hx
      exact (heq ▸ image_mono (f := Ψ t) hsub : K ⊆ Ψ t '' V) hxK
  have hinv := inv C hCR (fun _ hx => (connectedComponentIn_eq hx).symm.subset)
  have cmap (t : ℝ) (ht : 0 ≤ t) : MapsTo (Ψ t) C C :=
    image_subset_iff.mp (hinv t ht).subset
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hpR
  refine ⟨?_, hconn, hinv, internallyChainTransitive_of_recurrent hconn.2 ?_⟩
  · let : CompactSpace R := isCompact_iff_compactSpace.mp hR
    change IsCompact (connectedComponentIn R p)
    rw [connectedComponentIn_eq_image hpR]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  intro x hx
  have hxR := hCR hx
  refine ⟨hx, ?_⟩
  intro ε hε T hT
  obtain ⟨r, hr, hsmall, hflow⟩ := exists_chain_transfer_radius hD hΨ hT hε
  obtain ⟨V, hv, hxV, hs, hproj, δ, hδ, hstay⟩ := component_neighborhood hR hxR hr
  rw [← connectedComponentIn_eq hx] at hproj
  have vmap (t : ℝ) (ht : 0 ≤ t) : MapsTo (Ψ t) V V :=
    image_subset_iff.mp (inv V hv hs t ht).subset
  have hret := (ChainRecurrentIn.internal hxR hD hΨ hmap hadd).2 _ (lt_min hr hδ) T hT
  have hc := hret.subdivide (fun y hy => hadd y hy.1) (lt_min hr hδ) hT
  have hc' := restrict_chain hc hT (min_le_right _ _) hxV vmap hstay
  exact (hc'.mono (min_le_left r δ) Subset.rfl).transfer hsmall cmap hproj
    (fun t ht a ha b hb => hflow t ht a (hv ha).1 b (hCR hb).1)
    hx hx (by rwa [dist_self]) (by rwa [dist_self])

/-- Every recurrent point belongs to a compact connected equality-invariant
internally chain transitive set of recurrent points. -/
theorem ChainRecurrentIn.exists_compact_chain_set (hp : ChainRecurrentIn Ψ D p)
    (hD : IsCompact D)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hmap : ∀ t ≥ 0, MapsTo (Ψ t) D D)
    (hadd : ∀ x ∈ D, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x))
    (hzero : ∀ x ∈ D, Ψ 0 x = x) :
    ∃ K : Set E, p ∈ K ∧ IsCompact K ∧ IsConnected K ∧
      K ⊆ {x | ChainRecurrentIn Ψ D x} ∧ (∀ t ≥ 0, Ψ t '' K = K) ∧
      InternallyChainTransitive Ψ K := by
  obtain ⟨hc, hconn, hinv, hchain⟩ := hp.component_properties hD hΨ hmap hadd hzero
  exact ⟨_, mem_connectedComponentIn hp, hc, hconn, connectedComponentIn_subset _ _, hinv, hchain⟩

end CQL
