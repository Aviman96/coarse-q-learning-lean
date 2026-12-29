module

public import CQL.PeriodRegion.LocalSides
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# The label vanishes outside a simply connected neighborhood

The chart can reverse the orientation. Only continuity and injectivity
matter here. The whole orbit lies in the indicated domain, so a logarithm
on that domain gives the same value at the ends of the traversal.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology

abbrev Plane := ℝ × ℝ

structure Loop (γ : ℝ → Plane) (φ : Plane → ℂ) (a c : ℝ) : Prop where
  continuous : Continuous γ
  chart : Continuous φ
  injective : Function.Injective φ
  order : a ≤ c
  closed : γ c = γ a
  covers : range γ ⊆ γ '' Icc a c

def label (γ : ℝ → Plane) (φ : Plane → ℂ) (a c : ℝ) (x : Plane) :=
  inc (φ ∘ γ) a c (φ x)

def inside (γ : ℝ → Plane) (φ : Plane → ℂ) (a c : ℝ) :=
  {x | x ∉ range γ ∧ label γ φ a c x ≠ 0}

namespace Loop
variable {γ : ℝ → Plane} {φ : Plane → ℂ} {a c : ℝ} (h : Loop γ φ a c)
  {x y : Plane} {D : Set Plane}
include h

theorem compact : IsCompact (range γ) := by
  rw [Subset.antisymm h.covers (image_subset_range _ _)]
  exact isCompact_Icc.image h.continuous

theorem outside [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
    (hd : range γ ⊆ D) (hx : x ∉ D) : label γ φ a c x = 0 := by
  let f (z : D) := φ z - φ x
  have hn : ∀ z, f z ≠ 0 := by
    intro z hz
    exact hx ((h.injective (sub_eq_zero.mp hz)) ▸ z.property)
  obtain ⟨L,hL,hf⟩ := log_lift (show Continuous f by
    exact (h.chart.comp continuous_subtype_val).sub continuous_const) hn
  let u : ℝ → D := fun t => ⟨γ t,hd (mem_range_self t)⟩
  have hu : Continuous u := h.continuous.subtype_mk _
  have hl : LogOn (φ ∘ γ) a c (φ x) (L ∘ u) :=
    ⟨(hL.comp hu).continuousOn,fun t _ => hf (u t)⟩
  have he : u c = u a := Subtype.ext h.closed
  rw [label,hl.increment h.order,Function.comp_apply,Function.comp_apply,he,sub_self]

theorem subset_domain (ho : IsOpen D) (hs : IsSimplyConnected D)
    (hd : range γ ⊆ D) : inside γ φ a c ⊆ D := by
  let _ := ho.locallyPathConnectedSpace
  let _ := hs.simplyConnectedSpace
  exact fun _ hx => Classical.byContradiction (fun he => hx.2 (h.outside hd he))

theorem subset_convex (hs : Convex ℝ D) (hd : range γ ⊆ D) :
    inside γ φ a c ⊆ D := by
  let _ := hs.locallyPathConnectedSpace
  let _ := hs.contractibleSpace ((range_nonempty γ).mono hd)
  exact fun _ hx => Classical.byContradiction (fun he => hx.2 (h.outside hd he))

end Loop
end CQL.PeriodRegion
