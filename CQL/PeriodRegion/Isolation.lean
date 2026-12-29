module

public import CQL.PeriodRegion.NoAnnulus

/-!
# Isolation of every nonconstant periodic orbit

The isolating neighborhood is inside the field domain. Every trajectory
with a positive return meeting this neighborhood has exactly the original
image. This also excludes closed orbits that would merely visit the
neighborhood before leaving it.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {F : Plane → Plane} {D : Set Plane} {e : Plane} {γ : ℝ → Plane} {p : ℝ}

theorem coincide (hF : AnalyticOnNhd ℝ F D) {η : ℝ → Plane}
    (h : Entire D F γ) (hη : Entire D F η)
    {x : Plane} (hx : x ∈ range γ) (hy : x ∈ range η) : range γ = range η := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,hj⟩ := hy
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    exact hη.stays hF ⟨j,hj⟩ (h.segment i s)
  · rintro _ ⟨s,rfl⟩
    have hh := hη.segment j s
    rw [hj] at hh
    exact h.stays hF (mem_range_self i) hh

namespace SourceField
variable (h : SourceField D F e)
include h

theorem isolation (hγ : Entire D F γ) (hp : 0 < p) (hper : Function.Periodic γ p)
    (hn : ∃ t s, γ t ≠ γ s) :
    ∃ U, IsOpen U ∧ range γ ⊆ U ∧ U ⊆ D ∧ U ∩ returning D F = range γ ∧
      ∀ η, Entire D F η → (∃ q > (0:ℝ), Function.Periodic η q) →
        (U ∩ range η).Nonempty → range η = range γ := by
  obtain ⟨V,hv,hg,hi⟩ := isolation_of_empty_interior h.domain h.analytic hγ hp hper hn
    h.no_open_returns
  have hh {η : ℝ → Plane} {q : ℝ} (hη : Entire D F η)
      (hq : 0 < q) (he : Function.Periodic η q) : range η ⊆ returning D F := by
    rintro _ ⟨s,rfl⟩
    exact ⟨q,hq,by simpa only [he s] using hη.run s q⟩
  have hu := subset_inter hg hγ.mem
  refine ⟨V ∩ D,hv.inter h.domain,hu,inter_subset_right,?_,?_⟩
  · exact Subset.antisymm (fun _ hz => hi ⟨hz.1.1,hz.2⟩)
      (subset_inter hu (hh hγ hp hper))
  · rintro η hη ⟨q,hq,he⟩ ⟨z,hz,hy⟩
    exact coincide h.analytic hη hγ hy (hi ⟨hz.1,hh hη hq he hy⟩)

end SourceField
end CQL.PeriodRegion
