module

public import CQL.PeriodRegion.Labels

/-!
# Strict horizontal bounds for each enclosed point

The region is contained in every convex strip containing the curve.
Since it is open, it cannot meet the extreme vertical lines.
-/

@[expose] public section
noncomputable section
namespace CQL.PeriodRegion
open Set Filter
open scoped Topology

namespace Loop
variable {γ : ℝ → Plane} {φ : Plane → ℂ} {a c : ℝ} (h : Loop γ φ a c)
  {x y : Plane} {D : Set Plane}
include h

theorem horizontal {l u : ℝ} (hl : ∀ z ∈ range γ, l ≤ z.1)
    (hu : ∀ z ∈ range γ, z.1 ≤ u) (hx : x ∈ inside γ φ a c) :
    l < x.1 ∧ x.1 < u := by
  let L : Plane →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  have hc : Continuous (fun t : ℝ => (t,x.2)) := continuous_id.prodMk continuous_const
  have he : ∀ᶠ t : ℝ in 𝓝 x.1, (t,x.2) ∈ inside γ φ a c :=
    (hc.tendsto x.1).eventually (h.open_inside.eventually_mem hx)
  obtain ⟨s,hs,hs'⟩ := (he.filter_mono (nhdsWithin_le_nhds (s := Iio x.1)) |>.and
    self_mem_nhdsWithin).exists
  obtain ⟨t,ht,ht'⟩ := (he.filter_mono (nhdsWithin_le_nhds (s := Ioi x.1)) |>.and
    self_mem_nhdsWithin).exists
  have h₁ : l ≤ s :=
    h.subset_convex (convex_halfSpace_ge L.isLinear l) (fun _ hz => hl _ hz) hs
  have h₂ : t ≤ u :=
    h.subset_convex (convex_halfSpace_le L.isLinear u) (fun _ hz => hu _ hz) ht
  exact ⟨h₁.trans_lt hs',lt_of_lt_of_le ht' h₂⟩

theorem narrower {p q r s : Plane} (hp : ∀ z ∈ range γ, p.1 ≤ z.1)
    (hq : ∀ z ∈ range γ, z.1 ≤ q.1)
    (hr : r ∈ inside γ φ a c) (hs : s ∈ inside γ φ a c) :
    s.1 - r.1 < q.1 - p.1 := by
  exact sub_lt_sub (h.horizontal hp hq hs).2 (h.horizontal hp hq hr).1

end Loop
end CQL.PeriodRegion
