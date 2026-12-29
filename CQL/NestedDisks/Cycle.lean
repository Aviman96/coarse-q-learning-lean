module

public import CQL.PeriodRegion.Isolation

/-!
# A closed orbit and its filled region

December 24, E.6, lines 5788–5799. We use the label of an actual traversal
at a transverse section. The frontier is precisely the orbit, by transport
of one boundary point along the flow. The region is compactly contained
in the simply connected domain.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks
open Set Filter AnalyticFlow PeriodRegion
open scoped Topology

/-- A nonstationary periodic solution and its auxiliary transverse section. -/
structure Cycle (D : Set Plane) (F : Plane → Plane) where
  γ : ℝ → Plane
  entire : Entire D F γ
  p : ℝ
  pos : 0 < p
  periodic : Function.Periodic γ p
  moves : ∃ t s, γ t ≠ γ s
  sec : Section D F γ

namespace Cycle
variable {D : Set Plane} {F : Plane → Plane} {γ : ℝ → Plane} {p : ℝ}
  {x y : Plane}

/-- No Poincaré map, least period or enclosure data are required from a user. -/
def ofPeriodic (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Entire D F γ) (hp : 0 < p) (hper : Function.Periodic γ p)
    (hn : ∃ t s, γ t ≠ γ s) : Cycle D F :=
  ⟨γ,h,p,hp,hper,hn,(section_exists hD hF h hp hper hn).some⟩

variable (A : Cycle D F)

def orbit := range A.γ
def winding := label A.γ A.sec.φ A.sec.a A.sec.c
def inner := inside A.γ A.sec.φ A.sec.a A.sec.c
def disk := filled A.γ A.sec.φ A.sec.a A.sec.c

theorem mem_inner : x ∈ A.inner ↔ x ∉ A.orbit ∧ A.winding x ≠ 0 := Iff.rfl
theorem disk_eq : A.disk = A.orbit ∪ A.inner := rfl
theorem in_disk : A.orbit ⊆ A.disk := subset_union_left
theorem inner_subset : A.inner ⊆ A.disk := subset_union_right
theorem inner_open : IsOpen A.inner := A.sec.cut.toLoop.open_inside
theorem inner_nonempty : A.inner.Nonempty := by
  obtain ⟨x,_,hx⟩ := A.sec.inner_near univ_mem
  exact ⟨x,hx⟩
theorem orbit_compact : IsCompact A.orbit := A.sec.cut.toLoop.compact
theorem orbit_connected : IsConnected A.orbit := isConnected_range A.entire.continuous
theorem compact : IsCompact A.disk := A.sec.cut.toLoop.compact_filled
theorem subset (hD : IsOpen D) (hs : IsSimplyConnected D) : A.disk ⊆ D :=
  A.sec.cut.toLoop.filled_domain hD hs A.entire.mem

theorem saturated (hF : AnalyticOnNhd ℝ F D) : Saturated D F A.disk :=
  fun _ _ _ hr => A.sec.cut.toLoop.filled_invariant hF A.entire hr

theorem moving (hF : AnalyticOnNhd ℝ F D) (hx : x ∈ A.orbit) :
    x ∈ returning D F ∧ F x ≠ 0 := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨hr,hn⟩ := periodic_return_data hF A.entire.mem A.entire.curve A.periodic A.moves s
  exact ⟨⟨A.p,A.pos,hr⟩,hn⟩

theorem disjoint (hF : AnalyticOnNhd ℝ F D) (B : Cycle D F) (hne : A.orbit ≠ B.orbit) :
    Disjoint A.orbit B.orbit :=
  disjoint_left.mpr fun _ hx hy => hne (coincide hF A.entire B.entire hx hy)

theorem boundary (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) :
    frontier A.disk = A.orbit := by
  have sub : frontier A.disk ⊆ A.orbit := by
    intro x hx
    exact (A.compact.isClosed.frontier_subset hx).resolve_right
      (fun hi => hx.2 (interior_maximal A.inner_subset A.inner_open hi))
  obtain ⟨x,hx⟩ := nonempty_frontier_iff.mpr
    ⟨A.orbit_connected.nonempty.mono A.in_disk,A.compact.ne_univ⟩
  refine Subset.antisymm sub ?_
  obtain ⟨s,hs⟩ := sub hx
  rintro _ ⟨t,rfl⟩
  have hr := A.entire.segment s t
  rw [hs] at hr
  exact ⟨subset_closure (A.in_disk (mem_range_self _)),fun hi =>
    hx.2 ((A.saturated hF).interior hD hF (backwards hr) hi)⟩

theorem interior_disk (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) :
    interior A.disk = A.inner := by
  refine Subset.antisymm ?_ (interior_maximal A.inner_subset A.inner_open)
  intro x hx
  refine (interior_subset hx).resolve_left ?_
  intro h
  have hb : x ∈ frontier A.disk := (A.boundary hD hF).symm ▸ h
  exact hb.2 hx

theorem closure_inner (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) :
    closure A.inner = A.disk := by
  refine Subset.antisymm (closure_minimal A.inner_subset A.compact.isClosed) ?_
  rintro x (⟨t,rfl⟩ | hi)
  · have hs : Saturated D F A.inner :=
      fun _ _ _ hr => A.sec.cut.toLoop.inside_invariant hF A.entire hr
    exact hs.closure hD hF (A.entire.segment 0 t) A.sec.cut.adherent
  exact subset_closure hi

theorem same_label {s : Set Plane} (hs : IsPreconnected s)
    (hn : ∀ z ∈ s, z ∉ A.orbit) (hx : x ∈ s) (hy : y ∈ s) :
    A.winding x = A.winding y :=
  A.sec.cut.toLoop.along (f := id) hs continuousOn_id hn hx hy

theorem inside_of_connected {s : Set Plane} (hs : IsPreconnected s)
    (hn : ∀ z ∈ s, z ∉ A.orbit) (hx : x ∈ s) (hi : x ∈ A.inner) : s ⊆ A.inner :=
  fun z hz => ⟨hn z hz,fun h => hi.2 ((A.same_label hs hn hx hz).trans h)⟩

end Cycle
end CQL.NestedDisks
