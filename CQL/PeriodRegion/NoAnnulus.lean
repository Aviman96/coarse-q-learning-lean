module

public import CQL.PeriodRegion.Width

/-!
# No open region of periodic points

Take a cycle through an interior point of the returning set. Its compact
filled region cuts out a compact collection of interior returning points.
An orbit there maximizing the least first coordinate admits a still more
interior orbit. This contradicts maximality even if the maximizing orbit
is the original boundary cycle. Thus no open period annulus can exist.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {F : Plane → Plane} {D : Set Plane} {e x : Plane}

namespace SourceField
variable (h : SourceField D F e)
include h

theorem no_open_returns : interior (returning D F) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z hz
  obtain ⟨γ,hγ,he,⟨S⟩⟩ := h.orbit_section hz
  have ho : γ 0 ∈ interior (returning D F) := by rwa [he]
  have hm : γ 0 ∈ S.region := ⟨Or.inl (mem_range_self 0),subset_closure ho⟩
  have hr := S.region_subset h hγ
  obtain ⟨l,x,hx,hmax,hl⟩ := maximal_leftmost h.domain h.analytic S.compact_region
    ⟨_,hm⟩ (hr.trans interior_subset)
  have improve {η : ℝ → Plane} (hη : Entire D F η) (T : Section D F η)
      (hm : x ∈ range η) {y : Plane} (hy : y ∈ S.region)
      (hi : y ∈ inside η T.φ T.a T.c) : False := by
    obtain ⟨t,p,hp,hp'⟩ := (hl y hy).1
    obtain ⟨s,w,hw,hw'⟩ := T.strict_lower h.analytic hη hm hi hp
    have hh := ((hl x hx).2 s w hw).trans_lt hw'
    exact hh.not_ge (hp'.trans_le (hmax hy))
  rcases hx.1 with h₁ | h₁
  · obtain ⟨y,hy,hi⟩ := S.inner_near (isOpen_interior.mem_nhds ho)
    exact improve hγ S h₁ ⟨Or.inr hi,subset_closure hy⟩ hi
  · have hh := hr hx
    obtain ⟨η,hη,hx',⟨T⟩⟩ := h.orbit_section hh
    have hn : inside γ S.φ S.a S.c ∩ interior (returning D F) ∈ 𝓝 (η 0) := by
      rw [hx']
      exact inter_mem (S.cut.toLoop.open_inside.mem_nhds h₁) (isOpen_interior.mem_nhds hh)
    obtain ⟨y,⟨hy,hz⟩,hi⟩ := T.inner_near hn
    exact improve hη T ⟨0,hx'⟩ ⟨Or.inr hy,subset_closure hz⟩ hi

theorem no_annulus {A : Set Plane} (ha : IsOpen A) (hn : A.Nonempty)
    (hp : ∀ x ∈ A, ∃ t > (0:ℝ), Reaches D F x t x) : False := by
  obtain ⟨x,hx⟩ := hn
  have hsub : A ⊆ returning D F := fun _ h => hp _ h
  have hi := interior_maximal hsub ha
  rw [h.no_open_returns] at hi
  exact hi hx

end SourceField
end CQL.PeriodRegion
