module

public import CQL.PlanarChains.Barrier

/-!
# Reduction to a nonconstant periodic orbit

A compact regular set with a forward trajectory contains a cycle.
If the cycle is relatively open in the internal set, invariance
and the chain condition force equality.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}

namespace Internal
variable (h : Internal D F K Φ)
include h

theorem has_cycle (H : SourceField D F e) (hne : e ∉ K) :
    ∃ γ : ℝ → Plane, ∃ p > (0:ℝ), Entire D F γ ∧ Function.Periodic γ p ∧
      (∃ t s, γ t ≠ γ s) ∧ range γ ⊆ K := by
  obtain ⟨x,hx⟩ := h.nonempty
  have sol := h.forward.sol x hx
  have hm : realTimeLimits (fun t => Φ t x) ⊆ K :=
    realTimeLimits_subset h.compact.isClosed
      ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => sol.mem ht)
  have hr : ∀ z ∈ K, F z ≠ 0 :=
    fun z hz he => hne ((H.unique z (h.subset hz) he) ▸ hz)
  obtain ⟨γ,p,hp,hd,hper,hn,he⟩ := PlanarLimit.poincare_bendixson
    (fun z hz => (H.analytic z (h.subset hz)).contDiffAt) h.compact sol
    (fun z hz => hr z (hm hz))
  rw [he] at hm
  exact ⟨γ,p,hp,⟨hm.trans h.subset,fun t _ => (hd t).hasDerivWithinAt⟩,hper,hn,hm⟩

theorem only_cycle (hF : AnalyticOnNhd ℝ F D) (hg : Entire D F γ)
    {p : ℝ} (hp : 0 < p) (hper : Function.Periodic γ p) (hm : range γ ⊆ K)
    (hi : ∀ z ∈ range γ, ∀ᶠ w in 𝓝 z, w ∈ K → w ∈ range γ) : K = range γ := by
  let B := {w | w ∈ K → w ∈ range γ}
  have hh : range γ ⊆ interior B :=
    fun z hz => mem_interior_iff_mem_nhds.mpr (hi z hz)
  have hc : IsCompact (range γ) := by
    have he := Subset.antisymm (period_image hp hper 0) (image_subset_range _ _)
    rw [he]
    exact isCompact_Icc.image hg.continuous
  have ht : K ⊆ B := by
    refine h.barrier (σ := 1) (Or.inl rfl) zero_lt_one hc hh ?_
      (hm (mem_range_self 0)) (mem_range_self 0)
    intro a hak hab b _ s _ hr
    exact hg.stays hF (hab hak) hr
  exact Subset.antisymm (fun _ hz => ht hz hz) hm

end Internal
end CQL.PlanarChains
