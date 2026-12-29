module

public import CQL.PlanarChains.TubeInterior

/-!
# An internal chain cannot leave the cycle on either side

Adjoin to the tube the complement of the chosen invariant side.
Its points off the cycle already lie in the interior there. This
prevents an internal chain from bypassing the section via the other
side, including when that side has the opposite time direction.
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

def core (K : Set Plane) (b : ℝ) : Set Plane :=
  (K \ region S L.p) ∪ L.tube b L.cap

theorem traps (hF : AnalyticOnNhd ℝ F D) (hg : Entire D F γ)
    {a b M : ℝ} (hs : L.Step a b σ) (hm : L.cap ≤ M)
    (hx : x ∈ L.outer a M) (hy : y ∈ K) (ht : 2*M ≤ σ*t)
    (hr : Reaches D F x t y) : y ∈ L.core K b := by
  rcases hx with hn | hh
  · exact Or.inl ⟨hy,fun h => hn (L.stays hF hg (backwards hr) h)⟩
  · exact Or.inr (hs.long hF hm hh ht hr)

theorem barrier_interior (hF : AnalyticOnNhd ℝ F D) (hg : Entire D F γ)
    {a b M : ℝ} (hb : 0 ≤ b) (hw : L.tube b L.cap ⊆ interior (L.outer a M)) :
    L.core K b ⊆ interior (L.outer a M) := by
  rintro z (hz | hz)
  · by_cases hm : z ∈ range γ
    · exact hw (L.cycle_in_tube hF hg hb hm)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [L.closed_off hm hz.2] with w hn
    exact Or.inl hn
  · exact hw hz

theorem excluded (H : SourceField D F e) (hg : Entire D F γ)
    (h : Internal D F K Φ) (hm : range γ ⊆ K) : ∀ x ∈ K, x ∉ region S L.p := by
  intro x hx hr
  let M := L.cap + 1
  have hp : L.cap < M := lt_add_one _
  have ha := ((L.step H hg).and (L.wider H.domain H.analytic hg hp)).and
    ((L.compact_tubes H.domain H.analytic hg hr.1 M).and
      (small_closed (L.compact_tubes H.domain H.analytic hg hr.1 L.cap)))
  obtain ⟨a,⟨⟨hs,hw⟩,⟨ht,hc⟩⟩,hpos⟩ := ((ha.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨b,σ,hs'⟩ := hs hpos
  have hb : b ∈ Icc 0 a := ⟨hs'.nonneg,hs'.smaller.le⟩
  have hk : IsCompact (L.core K b) :=
    (h.compact.inter_right L.isOpen_region.isClosed_compl).union (hc b hb).1
  have hi : L.core K b ⊆ interior (L.outer a M) :=
    L.barrier_interior H.analytic hg hs'.nonneg (hw b hs'.smaller)
  have he : γ 0 ∈ L.core K b := Or.inr
    (L.cycle_in_tube H.analytic hg hs'.nonneg (mem_range_self 0))
  have hs₀ : K ⊆ L.outer a M := by
    refine h.barrier hs'.sign (mul_pos two_pos (L.cap_pos.trans hp)) hk hi ?_
      (hm (mem_range_self 0)) he
    intro u _ hu v hv s htime hh
    exact L.traps H.analytic hg hs' hp.le hu hv htime hh
  exact ht.2 ((hs₀ hx).resolve_left (fun hn => hn hr))

end Side
end CQL.PlanarChains
