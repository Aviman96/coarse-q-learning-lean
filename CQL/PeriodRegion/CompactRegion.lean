module

public import CQL.PeriodRegion.Source

/-!
# Compact regular region from a single orbit in the open returning set

Intersect the filled orbit with the closure of the returning interior.
Both sets are saturated on the original domain. The intersection is
regular by repulsion at the unique source and so lies wholly inside
the returning interior by the regular limit argument.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {F : Plane → Plane} {D : Set Plane} {e x : Plane} {γ : ℝ → Plane}

namespace Section
variable (S : Section D F γ)

def region := filled γ S.φ S.a S.c ∩ closure (interior (returning D F))

theorem compact_region : IsCompact S.region :=
  S.cut.toLoop.compact_filled.inter_right isClosed_closure

theorem region_subset (h : SourceField D F e) (hγ : Entire D F γ) :
    S.region ⊆ interior (returning D F) := by
  have hd : S.region ⊆ D :=
    inter_subset_left.trans (S.cut.toLoop.filled_domain h.domain h.simple hγ.mem)
  have hc : S.region ⊆ closure (interior (returning D F)) := inter_subset_right
  have ha := ((returning_saturated h.analytic).interior h.domain h.analytic).closure
    h.domain h.analytic
  have hs : Saturated D F S.region := by
    intro x t y hr hx
    exact ⟨S.cut.toLoop.filled_invariant h.analytic hγ hr hx.1,ha hr hx.2⟩
  exact interior_of_regular_closure h.domain h.analytic S.compact_region hd hs
    (fun _ hx => h.regular (hd hx) (hc hx)) hc

theorem inner_near {U : Set Plane} (hu : U ∈ 𝓝 (γ 0)) :
    ∃ y ∈ U, y ∈ inside γ S.φ S.a S.c :=
  mem_closure_iff_nhds.mp S.cut.adherent U hu

theorem strict_lower (hF : AnalyticOnNhd ℝ F D) (hγ : Entire D F γ)
    (hx : x ∈ range γ) {y z : Plane} (hy : y ∈ inside γ S.φ S.a S.c)
    {t : ℝ} (hr : Reaches D F y t z) : ∃ s w, Reaches D F x s w ∧ w.1 < z.1 := by
  obtain ⟨p,hp,hmin⟩ := S.cut.toLoop.compact.exists_isMinOn
    (range_nonempty γ) continuous_fst.continuousOn
  obtain ⟨q,_,hmax⟩ := S.cut.toLoop.compact.exists_isMaxOn
    (range_nonempty γ) continuous_fst.continuousOn
  have hz := S.cut.toLoop.inside_invariant hF hγ hr hy
  have hl := S.cut.toLoop.horizontal (l := p.1) (u := q.1)
    (fun _ h => hmin h) (fun _ h => hmax h) hz
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hp
  exact ⟨j-i,γ j,hγ.segment i j,hl.1⟩

end Section
end CQL.PeriodRegion
