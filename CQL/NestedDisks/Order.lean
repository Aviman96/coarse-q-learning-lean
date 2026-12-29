module

public import CQL.NestedDisks.Components

/-!
# Inclusion of the filled regions

Once a cycle is in a filled region, the entire unbounded component of the
outer complement belongs to the exterior of the given cycle. No conditions
on the selections of periods or transverse sections are needed.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks.Cycle
open Set PeriodRegion

variable {D : Set Plane} {F : Plane → Plane} {x : Plane} (A B : Cycle D F)
  (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
include hD hF

theorem disk_subset (h : A.orbit ⊆ B.disk) : A.disk ⊆ B.disk := by
  obtain ⟨z,hz⟩ := nonempty_compl.mpr (A.compact.union B.compact).ne_univ
  have ha : z ∉ A.disk := fun h => hz (Or.inl h)
  have hb : z ∉ B.disk := fun h => hz (Or.inr h)
  obtain ⟨x,hx⟩ := A.inner_nonempty
  have hs : B.diskᶜ ⊆ A.orbitᶜ := fun _ h' hm => h' (h hm)
  have hh := (B.separation hD hF).2.1.isPreconnected.subset_connectedComponentIn hb hs
  rw [(A.components hD hF hx ha).2] at hh
  exact compl_subset_compl.mp hh

theorem same_disk (he : A.orbit = B.orbit) : A.disk = B.disk :=
  Subset.antisymm (A.disk_subset B hD hF (he ▸ B.in_disk))
    (B.disk_subset A hD hF (he.symm ▸ A.in_disk))

/-- The order is strict at the level of closed disks whenever the
two orbits differ. -/
theorem strict_subset (h : A.orbit ⊆ B.disk) (hne : A.orbit ≠ B.orbit) :
    A.disk ⊆ B.inner := by
  have hu : A.inner ⊆ B.inner := by
    rw [← A.interior_disk hD hF,← B.interior_disk hD hF]
    exact interior_mono (A.disk_subset B hD hF h)
  rintro x (hx | hx)
  · exact (h hx).resolve_left (disjoint_left.mp (A.disjoint hF B hne) hx)
  exact hu hx

theorem inside_of_meet (ha : x ∈ A.orbit) (hb : x ∈ B.inner) :
    A.disk ⊆ B.inner := by
  have hne : A.orbit ≠ B.orbit := fun h => hb.1 (show x ∈ B.orbit from h ▸ ha)
  have hs := B.inside_of_connected A.orbit_connected.isPreconnected
    (fun _ hz => disjoint_left.mp (A.disjoint hF B hne) hz) ha hb
  exact A.strict_subset B hD hF (hs.trans B.inner_subset) hne

/-- Two filled regions with a common inside point are nested. -/
theorem nested_of_common (ha : x ∈ A.inner) (hb : x ∈ B.inner) :
    A.orbit = B.orbit ∨ A.disk ⊆ B.inner ∨ B.disk ⊆ A.inner := by
  by_cases h : A.orbit = B.orbit
  · exact Or.inl h
  by_cases hm : ∃ y ∈ A.orbit, y ∈ B.inner
  · obtain ⟨y,hy,hy'⟩ := hm
    exact Or.inr (Or.inl (A.inside_of_meet B hD hF hy hy'))
  have hn : ∀ z ∈ B.disk, z ∉ A.orbit := by
    rintro z (hz | hz) hy
    · exact disjoint_left.mp (A.disjoint hF B h) hy hz
    exact hm ⟨z,hy,hz⟩
  exact Or.inr (Or.inr (A.inside_of_connected (B.separation hD hF).2.2.1.isPreconnected
    hn (B.inner_subset hb) ha))

end CQL.NestedDisks.Cycle
