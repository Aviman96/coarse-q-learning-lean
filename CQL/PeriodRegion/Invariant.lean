module

public import CQL.PeriodRegion.Section

/-!
# Conservation of the label along disjoint trajectories

The times may have either sign. Every use of the flow is justified
on the entire segment traversed.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {γ : ℝ → Plane} {F : Plane → Plane} {D : Set Plane}
  {φ : Plane → ℂ} {a c : ℝ} {x y : Plane} {s t : ℝ}

namespace Loop
variable (h : Loop γ φ a c) (hF : AnalyticOnNhd ℝ F D) (he : Entire D F γ)
include h hF he

theorem conserved (hr : Reaches D F x t y) (hx : x ∉ range γ) :
    label γ φ a c x = label γ φ a c y := by
  obtain ⟨f,rfl,rfl,hm,hd⟩ := hr
  have hc : ContinuousOn f (uIcc 0 t) := fun r h => (hd r h).continuousWithinAt
  have hn : ∀ r ∈ uIcc 0 t, f r ∉ range γ := by
    intro r hr
    have hu := uIcc_subset_uIcc_left hr
    have hz : Reaches D F (f 0) r (f r) := ⟨f,rfl,rfl,hm.mono_left hu,hd.mono hu⟩
    exact fun hh => hx ((he.same_orbit hF hz).mpr hh)
  exact h.along isPreconnected_Icc hc hn left_mem_uIcc right_mem_uIcc

theorem inside_invariant (hr : Reaches D F x t y) (hx : x ∈ inside γ φ a c) :
    y ∈ inside γ φ a c :=
  ⟨mt (he.same_orbit hF hr).mpr hx.1,
    fun hz => hx.2 ((h.conserved hF he hr hx.1).trans hz)⟩

theorem filled_invariant (hr : Reaches D F x t y) (hx : x ∈ filled γ φ a c) :
    y ∈ filled γ φ a c := by
  rcases hx with hx | hx
  · exact Or.inl (he.stays hF hx hr)
  · exact Or.inr (h.inside_invariant hF he hr hx)

end Loop

namespace Section
variable (S : Section D F γ)
include S

theorem preserves_sides (hF : AnalyticOnNhd ℝ F D) (he : Entire D F γ) :
    ∀ᶠ r in 𝓝 S.u, (r < S.u → S.P r < S.u) ∧ (S.u < r → S.u < S.P r) := by
  obtain ⟨p,q,hne,hs⟩ := S.cut.separation
  have ht := S.analytic.continuousAt.tendsto
  rw [S.fixed] at ht
  filter_upwards [hs,ht.eventually hs,S.returns] with r hr hp hh
  have rr := hh.2.2.2.1
  have hn (hne' : r ≠ S.u) : S.P r ≠ S.u := by
    intro hz
    have hm := he.stays hF (t := -(S.τ r)) (x := S.line (S.P r))
      (by rw [hz,S.cut.base]; exact mem_range_self _) (backwards rr)
    exact hr.1 hne' hm
  constructor
  · intro hl
    rcases (hn hl.ne).lt_or_gt with h | h
    · exact h
    exact (hne ((hr.2.1 hl).symm.trans
      ((S.cut.toLoop.conserved hF he rr (hr.1 hl.ne)).trans (hp.2.2 h)))).elim
  · intro hl
    rcases (hn hl.ne').lt_or_gt with h | h
    · exact (hne ((hp.2.1 h).symm.trans
        ((S.cut.toLoop.conserved hF he rr (hr.1 hl.ne')).symm.trans (hr.2.2 hl)))).elim
    exact h

end Section
end CQL.PeriodRegion
