module

public import CQL.PlanarChains.Iterate

/-!
# Compact tubes on a bounded time interval

Openness of the actual flow domain and continuity there suffice
to use a common width for a prescribed bounded time interval,
also avoiding any specified point off the cycle.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}
variable {S : Section D F γ}
namespace Side
variable (L : Side S)

theorem around (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hg : Entire D F γ) (hx : x ∉ range γ) (M : ℝ) :
    ∀ᶠ a in 𝓝 0, ∀ r ∈ Icc 0 a, ∀ t ∈ Icc (-M) M,
      (L.line r,t) ∈ domain D F ∧ flow D F (L.line r,t) ≠ x := by
  let G := {w : Plane × ℝ | w ∈ domain D F ∧ flow D F w ≠ x}
  have ho : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hc := (analyticOnNhd_flow hD hF w hw.1).continuousAt
    have hm : flow D F w ∈ ({x} : Set Plane)ᶜ := hw.2
    filter_upwards [(isOpen_domain hD hF).eventually_mem hw.1,
      hc.eventually (isClosed_singleton.isOpen_compl.eventually_mem hm)] with z hz hn
    exact ⟨hz,hn⟩
  have hh : ({γ 0} : Set Plane) ×ˢ Icc (-M) M ⊆ G := by
    rintro ⟨z,t⟩ ⟨hz,_⟩
    change z = γ 0 at hz
    subst z
    have hr := hg.run 0 t
    refine ⟨hr.mem_domain,?_⟩
    rw [hr.flow_eq hF]
    exact fun h => hx ⟨_,h⟩
  obtain ⟨U,V,hu,_,hU,hV,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hh
  have hh' : L.line 0 ∈ U := by rw [L.line_zero]; exact hU (mem_singleton _)
  filter_upwards [small_closed ((L.line_continuous.tendsto 0).eventually
    (hu.eventually_mem hh'))] with a ha r hr t ht
  exact h (show (L.line r,t) ∈ U ×ˢ V from ⟨ha r hr,hV ht⟩)

theorem compact_tubes (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hg : Entire D F γ) (hx : x ∉ range γ) (M : ℝ) :
    ∀ᶠ a in 𝓝 0, IsCompact (L.tube a M) ∧ x ∉ L.tube a M := by
  filter_upwards [L.around hD hF hg hx M] with a ha
  let J := Icc 0 a ×ˢ Icc (-M) M
  let f : ℝ × ℝ → Plane × ℝ := fun w => (L.line w.1,w.2)
  have hc : Continuous f := (L.line_continuous.comp continuous_fst).prodMk continuous_snd
  have he : L.tube a M = (flow D F ∘ f) '' J := by
    apply Subset.antisymm
    · rintro z ⟨r,hr,t,ht,hz⟩
      exact ⟨(r,t),⟨hr,ht⟩,hz.flow_eq hF⟩
    · rintro _ ⟨⟨r,t⟩,⟨hr,ht⟩,rfl⟩
      exact ⟨r,hr,t,ht,reaches_flow (ha r hr t ht).1⟩
  rw [he]
  constructor
  · apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    intro w hw
    exact ((analyticOnNhd_flow hD hF (f w) (ha _ hw.1 _ hw.2).1).continuousAt.comp
      (hc.continuousAt (x := w))).continuousWithinAt
  · rintro ⟨w,hw,heq⟩
    exact (ha _ hw.1 _ hw.2).2 heq

theorem cycle_in_tube (hF : AnalyticOnNhd ℝ F D) (hg : Entire D F γ)
    {b : ℝ} (hb : 0 ≤ b) : range γ ⊆ L.tube b L.cap := by
  intro z hz
  obtain ⟨s,hs,rfl⟩ := period_image L.time_pos (L.period hF hg) 0 hz
  refine ⟨0,⟨le_rfl,hb⟩,s,⟨?_,?_⟩,?_⟩
  · linarith [hs.1,L.cap_pos]
  · unfold cap; linarith [hs.2,L.time_pos]
  · rw [L.line_zero]
    simpa using hg.run 0 s

end Side
end CQL.PlanarChains
