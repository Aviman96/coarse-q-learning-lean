module

public import CQL.PlanarChains.Tube

/-!
# Openness across the edge of a one-sided tube

At a point in the smaller tube reverse its represented segment
and perturb the resulting axis hit. Conservation of the side label
excludes the wrong half of the section. Points on the other side
are included in the wider barrier by definition.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}

theorem axis_near {A : ℝ → Plane} {u : ℝ}
    (hc : ContinuousAt F x) (ht : TransverseAxis F x A u) :
    ∀ᶠ r in 𝓝 u, TransverseAxis F (A r) A r := by
  rcases ht with ⟨rfl,rfl,hv⟩ | ⟨rfl,rfl,hv⟩
  · have hh : ContinuousAt (fun r : ℝ => (F (r,x.2)).2) x.1 :=
      (hc.comp (show ContinuousAt (fun r : ℝ => (r,x.2)) x.1 by fun_prop)).snd
    filter_upwards [(hh.ne_iff_eventually_ne continuousAt_const).mp hv] with r hr
    exact Or.inl ⟨rfl,rfl,hr⟩
  · have hh : ContinuousAt (fun r : ℝ => (F (x.1,r)).1) x.2 :=
      (hc.comp (show ContinuousAt (fun r : ℝ => (x.1,r)) x.2 by fun_prop)).fst
    filter_upwards [(hh.ne_iff_eventually_ne continuousAt_const).mp hv] with r hr
    exact Or.inr ⟨rfl,rfl,hr⟩

variable {S : Section D F γ}
namespace Side
variable (L : Side S)

def outer (a M : ℝ) : Set Plane := (region S L.p)ᶜ ∪ L.tube a M

theorem near_hit (hF : AnalyticOnNhd ℝ F D) (hg : Entire D F γ) :
    ∀ᶠ r in 𝓝 0, TransverseAxis F (L.line r) S.line (L.coord r) ∧
      ∀ᶠ s in 𝓝 (L.coord r), S.line s ∈ region S L.p ↔ 0 < L.offset s := by
  have hc := (hF _ (hg.mem (mem_range_self 0))).continuousAt
  exact L.near.eventually ((axis_near hc S.axis).and L.tests.eventually_nhds)

theorem wider (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hg : Entire D F γ) {M : ℝ} (hm : L.cap < M) :
    ∀ᶠ a in 𝓝 0, ∀ b < a, L.tube b L.cap ⊆ interior (L.outer a M) := by
  filter_upwards [small_closed (L.near_hit hF hg)] with a ha b hb
  rintro z ⟨r,hr,t,ht,hz⟩
  obtain ⟨ha',hn⟩ := ha r ⟨hr.1,hr.2.trans hb.le⟩
  obtain ⟨τ,q,ht',hq,hτ,hc,he⟩ := axis_hit hD hF (backwards hz) ha'
  have htime : τ z ∈ Ioo (-M) M := by
    rw [ht']
    constructor <;> linarith [ht.1,ht.2]
  have hw : L.offset (L.coord r) < a := by rw [L.offset_coord]; exact hr.2.trans_lt hb
  have hh := hc.tendsto
  rw [hq] at hh
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [he,hτ.eventually (isOpen_Ioo.eventually_mem htime),
    hh.eventually hn,hh.eventually (L.offset_continuous.continuousAt.eventually
      (gt_mem_nhds hw))] with w he' ht'' hn' hw'
  by_cases hx : w ∈ region S L.p
  · have hp := hn'.mp (L.stays hF hg he' hx)
    right
    refine ⟨L.offset (q w),⟨hp.le,le_of_lt hw'⟩,-τ w,?_,?_⟩
    · constructor <;> linarith [ht''.1,ht''.2]
    · rw [line,L.coord_offset]
      exact backwards he'
  · exact Or.inl hx

end Side
end CQL.PlanarChains
