module

public import CQL.PeriodRegion.ReturnSides
public import CQL.PeriodRegion.Saturated

/-!
# The boundary of the open returning region contains no regular cycle
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {γ : ℝ → Plane} {F : Plane → Plane} {D : Set Plane}
  {x : Plane} {p : ℝ}

/-- The interior of the returning set is a union of trajectories.
An isolated periodic orbit in its closure would already meet it. -/
theorem periodic_interior (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Entire D F γ) (hp : 0 < p) (hper : Function.Periodic γ p)
    (hn : ∃ t s, γ t ≠ γ s) (hx : x ∈ range γ)
    (hc : x ∈ closure (interior (returning D F))) :
    range γ ⊆ interior (returning D F) := by
  obtain ⟨S⟩ := section_exists hD hF h hp hper hn
  rcases S.alternatives hD hF h with hi | hi
  · exact hi
  obtain ⟨z,hz,ho⟩ := mem_closure_iff_nhds.mp hc _ (hi x hx)
  obtain ⟨t,rfl⟩ := hz (interior_subset ho)
  rintro _ ⟨s,rfl⟩
  exact (returning_saturated hF).interior hD hF (h.segment t s) ho

theorem isolation_of_empty_interior (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (h : Entire D F γ) (hp : 0 < p) (hper : Function.Periodic γ p)
    (hn : ∃ t s, γ t ≠ γ s)
    (hem : interior (returning D F) = ∅) :
    ∃ U, IsOpen U ∧ range γ ⊆ U ∧ U ∩ returning D F ⊆ range γ := by
  obtain ⟨S⟩ := section_exists hD hF h hp hper hn
  rcases S.alternatives hD hF h with hi | hi
  · exact (show γ 0 ∈ (∅ : Set Plane) from hem ▸ hi (mem_range_self 0)).elim
  · let U := {z | z ∈ returning D F → z ∈ range γ}
    refine ⟨interior U,isOpen_interior,?_,?_⟩
    · exact fun z hz => mem_interior_iff_mem_nhds.mpr (hi z hz)
    · exact fun _ hz => (interior_subset hz.1) hz.2

end CQL.PeriodRegion
