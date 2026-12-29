module

public import CQL.PeriodRegion.Isolation

/-!
# Internal chains and signed barriers

For a uniform contraction in reverse time, start the *forward* chain
outside the barrier. A jump ending in its core would have to start
in the wider set, and the preceding orbit segment then starts in the
core. Only reverse segments that actually exist are used.
-/

@[expose] public section
noncomputable section
namespace CQL.PlanarChains
open Set Filter AnalyticFlow PeriodRegion Persistence
open scoped Topology
variable {F : Plane → Plane} {D K : Set Plane} {Φ : ℝ → Plane → Plane}
  {e x y : Plane} {σ t : ℝ} {γ : ℝ → Plane}

structure Internal (D : Set Plane) (F : Plane → Plane) (K : Set Plane)
    (Φ : ℝ → Plane → Plane) : Prop where
  compact : IsCompact K
  nonempty : K.Nonempty
  subset : K ⊆ D
  forward : Forward K F Φ
  chains : InternallyChainTransitive Φ K

namespace Internal
variable (h : Internal D F K Φ)
include h

theorem segment (hx : x ∈ K) (ht : 0 ≤ t) : Reaches D F x t (Φ t x) := by
  have hh := h.forward.sol x hx
  have hs : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hm : MapsTo (fun s => Φ s x) (uIcc 0 t) D := fun _ hz => h.subset (hh.mem (hs hz))
  simpa only [sub_zero,h.forward.zero x hx] using reaches_of_curve hm (hh.curve.mono hs)

theorem propagate {W : Set Plane} {δ T : ℝ} (hd : 0 < δ) (ht : 0 < T)
    (step : ∀ a ∈ K, a ∈ W → ∀ b ∈ K, ∀ c ∈ K,
      ∀ s ≥ T, Reaches D F a s b → dist b c < δ → c ∈ W)
    (hx : x ∈ K) (hw : x ∈ W) (hy : y ∈ K) : y ∈ W := by
  obtain ⟨n,_,z,d,h₀,hn,hm,hu⟩ := h.chains x hx y hy δ hd T ht
  have all (i : ℕ) (hi : i ≤ n) : z i ∈ W := by
    induction i with
    | zero => rwa [h₀]
    | succ i ih =>
      have hi' : i < n := hi
      obtain ⟨hs,hb,hc⟩ := hu i hi'
      have hi₀ := hm i hi'.le
      exact step _ hi₀ (ih hi'.le) _ (hb _ ⟨ht.le.trans hs,le_rfl⟩) _ (hm _ hi)
        _ hs (h.segment hi₀ (ht.le.trans hs)) hc
  exact hn ▸ all n le_rfl

theorem barrier {A B : Set Plane} {T : ℝ} (hs : σ = 1 ∨ σ = -1)
    (hT : 0 < T) (ha : IsCompact A) (hi : A ⊆ interior B)
    (hstep : ∀ a ∈ K, a ∈ B → ∀ b ∈ K, ∀ s : ℝ, T ≤ σ*s →
      Reaches D F a s b → b ∈ A)
    (hx : x ∈ K) (hw : x ∈ A) : K ⊆ B := by
  obtain ⟨δ,hd,hδ⟩ := ha.exists_thickening_subset_open isOpen_interior hi
  have jump {a b : Plane} (hm : a ∈ A) (hdist : dist a b < δ) : b ∈ B :=
    interior_subset (hδ (Metric.mem_thickening_iff.mpr ⟨a,hm,by rwa [dist_comm]⟩))
  intro y hy
  rcases hs with rfl | rfl
  · apply h.propagate (W := B) hd hT _ hx (interior_subset (hi hw)) hy
    intro a hak hab b hbk c _ s hs hr hj
    exact jump (hstep a hak hab b hbk s (by simpa using hs) hr) hj
  · by_contra hb
    refine (h.propagate (W := Aᶜ) hd hT ?_ hy (fun h => hb (interior_subset (hi h)))
      hx) hw
    intro a hak haa b hbk c _ s hs hr hj hc
    exact haa (hstep b hbk (jump hc (by rwa [dist_comm])) a hak (-s)
      (by simpa using hs) (backwards hr))

end Internal
end CQL.PlanarChains
