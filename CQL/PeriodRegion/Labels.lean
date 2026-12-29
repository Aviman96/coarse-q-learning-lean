module

public import CQL.PeriodRegion.Outside

/-!
# A compact filled region and the two invariant labels
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology

def filled (γ : ℝ → Plane) (φ : Plane → ℂ) (a c : ℝ) :=
  range γ ∪ inside γ φ a c

namespace Loop
variable {γ : ℝ → Plane} {φ : Plane → ℂ} {a c : ℝ} (h : Loop γ φ a c)
  {x y : Plane} {D : Set Plane}
include h

theorem away (hx : x ∉ range γ) : ∀ t ∈ Icc a c, (φ ∘ γ) t ≠ φ x :=
  fun t _ he => hx ⟨t,h.injective he⟩

theorem locally (hx : x ∉ range γ) :
    ∀ᶠ y in 𝓝 x, y ∉ range γ ∧ label γ φ a c y = label γ φ a c x := by
  have he := inc_constant (h.chart.comp h.continuous) h.order (h.away hx) (congrArg φ h.closed)
  filter_upwards [h.compact.isClosed.isOpen_compl.eventually_mem hx,
    (h.chart.tendsto x).eventually he] with y hy heq
  exact ⟨hy,heq⟩

theorem along {X : Type*} [TopologicalSpace X] {f : X → Plane} {s : Set X} {u v : X}
    (hs : IsPreconnected s) (hf : ContinuousOn f s)
    (hn : ∀ t ∈ s, f t ∉ range γ) (hu : u ∈ s) (hv : v ∈ s) :
    label γ φ a c (f u) = label γ φ a c (f v) :=
  same (f := φ ∘ f) (h.chart.comp h.continuous) h.order (congrArg φ h.closed) hs
    (h.chart.comp_continuousOn hf) (fun t ht => h.away (hn t ht)) hu hv

theorem open_inside : IsOpen (inside γ φ a c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  filter_upwards [h.locally hx.1] with y hy
  exact ⟨hy.1,fun hz => hx.2 (hy.2.symm.trans hz)⟩

theorem closed_filled : IsClosed (filled γ φ a c) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have ho : x ∉ range γ := fun hm => hx (Or.inl hm)
  filter_upwards [h.locally ho] with y hy
  change y ∉ range γ ∪ inside γ φ a c
  rintro (hm | hm)
  · exact hy.1 hm
  · exact hx (Or.inr ⟨ho,fun he => hm.2 (hy.2.trans he)⟩)

theorem compact_filled : IsCompact (filled γ φ a c) := by
  obtain ⟨r,hr⟩ := h.compact.isBounded.subset_closedBall (0 : Plane)
  exact (isCompact_closedBall _ _).of_isClosed_subset h.closed_filled
    (union_subset hr (h.subset_convex (convex_closedBall _ _) hr))

theorem filled_domain (ho : IsOpen D) (hs : IsSimplyConnected D)
    (hd : range γ ⊆ D) : filled γ φ a c ⊆ D :=
  union_subset hd (h.subset_domain ho hs hd)

end Loop
end CQL.PeriodRegion
