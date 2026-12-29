module

public import CQL.PeriodRegion.Envelope

/-!
# A transverse line distinguishes two sides

Parameterize the line by its signed real coordinate. The loop may
have either orientation. One of the two neighboring intervals has
nonzero label, which places the base point in the closure of the
enclosed open region.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology

structure Cut (γ : ℝ → Plane) (φ : Plane → ℂ) (a c : ℝ) (L : ℝ → Plane) (u : ℝ)
    : Prop extends Loop γ φ a c where
  line : Continuous L
  base : L u = γ 0
  coordinate : ∀ t, φ (L t) = ((t-u : ℝ) : ℂ)
  crossing : ∃ b, Crossing (φ ∘ γ) a b c

namespace Cut
variable {γ : ℝ → Plane} {φ : Plane → ℂ} {a c u : ℝ} {L : ℝ → Plane}
  (h : Cut γ φ a c L u)
include h

theorem separation : ∃ p q : ℂ, p ≠ q ∧
    ∀ᶠ t in 𝓝 u, (t ≠ u → L t ∉ range γ) ∧
      (t < u → label γ φ a c (L t) = p) ∧ (u < t → label γ φ a c (L t) = q) := by
  obtain ⟨b,hb⟩ := h.crossing
  obtain ⟨p,q,hne,hl,hr⟩ := hb.sides
  have hc : Tendsto (fun t => t-u) (𝓝 u) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ => t-u) := by fun_prop
    simpa using ht.tendsto u
  refine ⟨p,q,hne,?_⟩
  filter_upwards [hc.eventually hb.avoids_near,
    hc.eventually (eventually_nhdsWithin_iff.mp hl),
    hc.eventually (eventually_nhdsWithin_iff.mp hr)] with t ht ht₁ ht₂
  refine ⟨?_,?_,?_⟩
  · intro hn he
    obtain ⟨s,hs,hs'⟩ := h.covers he
    apply ht (sub_ne_zero.mpr hn) s hs
    rw [Function.comp_apply,hs',h.coordinate]
  · intro hn
    rw [label,h.coordinate]
    exact ht₁ (sub_neg.mpr hn)
  · intro hn
    rw [label,h.coordinate]
    exact ht₂ (sub_pos.mpr hn)

theorem adherent : γ 0 ∈ closure (inside γ φ a c) := by
  obtain ⟨p,q,hne,hs⟩ := h.separation
  rw [← h.base,mem_closure_iff_nhds]
  intro U hu
  have ht := (h.line.tendsto u).eventually (show ∀ᶠ x in 𝓝 (L u), x ∈ U from hu)
  by_cases hp : p = 0
  · obtain ⟨t,⟨ht',he⟩,hh⟩ :=
      ((ht.and hs).filter_mono (nhdsWithin_le_nhds (s := Ioi u)) |>.and self_mem_nhdsWithin).exists
    have hu' : u < t := hh
    exact ⟨L t,ht',he.1 hu'.ne',fun hz => hne (hp.trans (hz.symm.trans (he.2.2 hu')))⟩
  · obtain ⟨t,⟨ht',he⟩,hh⟩ :=
      ((ht.and hs).filter_mono (nhdsWithin_le_nhds (s := Iio u)) |>.and self_mem_nhdsWithin).exists
    have hu' : t < u := hh
    exact ⟨L t,ht',he.1 hu'.ne,fun hz => hp ((he.2.1 hu').symm.trans hz)⟩

end Cut
end CQL.PeriodRegion
