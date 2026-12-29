module

public import CQL.PeriodRegion.Nearby

/-!
# A dichotomy for the entire periodic set near a regular orbit

A second returning trajectory has compact image. If the return map
has an isolated fixed point, minimize distance to the section center
among all nearby points on this second orbit. The nearer point
constructed in the preceding lemma contradicts minimality.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {γ : ℝ → Plane} {F : Plane → Plane} {D : Set Plane}
  {x : Plane}

namespace Section
variable (S : Section D F γ)
include S

theorem single (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) (he : Entire D F γ)
    (hi : ∀ᶠ r in 𝓝 S.u, r ≠ S.u → S.P r ≠ r) :
    ∀ᶠ r in 𝓝 S.u, S.line r ∈ returning D F → S.line r ∈ range γ := by
  obtain ⟨δ,hδ,hr⟩ := Metric.eventually_nhds_iff.mp (S.step hF he hi)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  intro r hd hx
  obtain ⟨η,hη,h0,hk,_⟩ := periodic_extension hD hF hx
  let A := Metric.closedBall S.u δ ∩ S.line ⁻¹' range η
  have ha : IsCompact A :=
    (isCompact_closedBall _ _).inter_right (hk.isClosed.preimage S.cut.line)
  have hm : r ∈ A := ⟨hd.le,0,h0⟩
  obtain ⟨s,hs,hmin⟩ := ha.exists_isMinOn ⟨r,hm⟩
    (show Continuous (fun t => dist t S.u) by fun_prop).continuousOn
  have hs' : S.line s ∈ range η := hs.2
  have hsδ : dist s S.u < δ := lt_of_le_of_lt (hmin hm) hd
  by_cases hu : s = S.u
  · rw [hu,S.cut.base] at hs'
    obtain ⟨t,ht⟩ := hs'
    have hz := hη.segment t 0
    rw [ht,h0] at hz
    exact he.stays hF (mem_range_self 0) hz
  obtain ⟨q,t,hq,ht⟩ := hr hsδ hu
  have hh : q ∈ A := ⟨(hq.trans hsδ).le,hη.stays hF hs' ht⟩
  exact (hq.not_ge (hmin hh)).elim

theorem alternatives (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D) (he : Entire D F γ) :
    (range γ ⊆ interior (returning D F)) ∨
    (∀ x ∈ range γ, ∀ᶠ y in 𝓝 x, y ∈ returning D F → y ∈ range γ) := by
  rcases isolated_zero S.alternative with hi | hi
  · left
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [S.meet hD hF he hx (S.returns.and hi)] with z hz
    obtain ⟨t,r,⟨hr,heq⟩,ht⟩ := hz
    refine transfer hF (backwards ht) ⟨S.τ r,hr.2.1,?_⟩
    simpa only [heq] using hr.2.2.2.1
  · right
    intro x hx
    filter_upwards [S.meet hD hF he hx (S.single hD hF he hi)] with z hz
    obtain ⟨t,r,hr,ht⟩ := hz
    intro h
    exact (he.same_orbit hF ht).mpr (hr (transfer hF ht h))

end Section
end CQL.PeriodRegion
