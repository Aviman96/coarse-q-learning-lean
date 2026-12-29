module

public import CQL.PeriodRegion.CompactRegion
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Maximizing the leftmost coordinate of a periodic orbit

An inner orbit has smaller horizontal width and, more particularly,
a strictly larger minimum of its first coordinate. This minimum is
upper semicontinuous since it is an attained infimum of the coordinates
at fixed times. No common bound for the periods is needed.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter AnalyticFlow
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {x : Plane}

def Leftmost (D : Set Plane) (F : Plane → Plane) (x : Plane) (l : ℝ) : Prop :=
  (∃ t y, Reaches D F x t y ∧ y.1 = l) ∧ ∀ t y, Reaches D F x t y → l ≤ y.1

theorem leftmost_exists (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hx : x ∈ returning D F) : ∃ l, Leftmost D F x l := by
  obtain ⟨γ,hγ,he,hk,_⟩ := periodic_extension hD hF hx
  obtain ⟨p,hp,hmin⟩ := hk.exists_isMinOn (range_nonempty γ) continuous_fst.continuousOn
  obtain ⟨s,rfl⟩ := hp
  refine ⟨(γ s).1,⟨s-0,γ s,?_,rfl⟩,?_⟩
  · rw [← he]
    exact hγ.segment 0 s
  intro t y hr
  have hm : x ∈ range γ := ⟨0,he⟩
  exact hmin (hγ.stays hF hm hr)

theorem maximal_leftmost (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hk : IsCompact K) (hn : K.Nonempty) (hr : K ⊆ returning D F) :
    ∃ (l : Plane → ℝ) (x : Plane), x ∈ K ∧ IsMaxOn l K x ∧
      ∀ y ∈ K, Leftmost D F y (l y) := by
  have hex (y : Plane) : ∃ b, y ∈ K → Leftmost D F y b := by
    by_cases h : y ∈ K
    · obtain ⟨b,hb⟩ := leftmost_exists hD hF (hr h)
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose l hl using hex
  have hc : UpperSemicontinuousOn l K := by
    intro x hx b hb
    obtain ⟨t,z,hz,he⟩ := (hl x hx).1
    have hu : {w : Plane | w.1 < b} ∈ 𝓝 z :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (he.trans_lt hb)
    filter_upwards [(near_end hD hF hz hu).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hyk
    obtain ⟨w,hw,hh⟩ := hy
    exact ((hl y hyk).2 t w hh).trans_lt hw
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hn hk
  exact ⟨l,x,hx,hm,hl⟩

end CQL.PeriodRegion
