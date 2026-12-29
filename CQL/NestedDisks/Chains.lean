module

public import CQL.Math.ChainLimits
public import CQL.PeriodRegion.Flow

/-!
# Internal chains on limits of periodic orbits

December 24, E.6, lines 5812–5819. The transfer argument subdivides
chains into hops of duration in [T, 2T]. The container only supports the
continuity estimate. No periodicity or invariance is imposed on it.
-/

@[expose] public section
open Set Filter
namespace CQL.NestedDisks
variable {E : Type*} [MetricSpace E] {Ψ : ℝ → E → E}

/-- Travel around the orbit as many times as needed for a prescribed lower time. -/
theorem periodic_chains {γ : ℝ → E} {p : ℝ} (hp : 0 < p) (hper : Function.Periodic γ p)
    (htr : ∀ t ≥ 0, ∀ s, Ψ t (γ s) = γ (t+s)) :
    (∀ t ≥ 0, Ψ t '' range γ = range γ) ∧ InternallyChainTransitive Ψ (range γ) ∧
    (∀ x ∈ range γ, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x)) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    apply Subset.antisymm
    · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨_, (htr _ ht a).symm⟩
    · rintro _ ⟨a,rfl⟩
      refine ⟨γ (a-t),mem_range_self _,?_⟩
      rw [htr _ ht,add_sub_cancel]
  · rintro _ ⟨a,rfl⟩ y hy ε he T hT
    obtain ⟨z,hz,rfl⟩ := PeriodRegion.period_image hp hper (T+a) hy
    have ht : T ≤ z-a := le_sub_iff_add_le.mpr hz.1
    change InternalChain Ψ (range γ) ε (Ici T) (γ a) (γ z)
    refine InternalChain.iff_transGen.mpr (.single
      ⟨mem_range_self _, mem_range_self _, z-a, ht, ?_, ?_⟩)
    · intro s hs
      exact ⟨_,(htr _ hs.1 a).symm⟩
    · rw [htr _ (hT.le.trans ht),sub_add_cancel,dist_self]
      exact he
  · rintro _ ⟨a,rfl⟩ t ht s hs
    rw [htr _ (add_nonneg ht hs),htr _ hs,htr _ ht,add_assoc]

/-- Equality invariance and internal chain transitivity for an arbitrary compact
Hausdorff limit in a common compact container. Periods can be unbounded. -/
theorem periodic_limit {D L : Set E} {K : ℕ → Set E} (hD : IsCompact D) (hL : IsCompact L)
    (hLD : L ⊆ D) (hsub : ∀ n, K n ⊆ D)
    (hcycles : ∀ n, ∃ γ : ℝ → E, ∃ p > (0:ℝ), Function.Periodic γ p ∧
      (∀ t ≥ 0, ∀ s, Ψ t (γ s) = γ (t+s)) ∧ K n = range γ)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hlim : ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      (∀ x ∈ K i, ∃ y ∈ L, dist x y < ε) ∧ (∀ y ∈ L, ∃ x ∈ K i, dist x y < ε)) :
    (∀ t ≥ 0, Ψ t '' L = L) ∧ InternallyChainTransitive Ψ L := by
  have H (i : ℕ) : (∀ t ≥ 0, Ψ t '' K i = K i) ∧ InternallyChainTransitive Ψ (K i) ∧
      (∀ x ∈ K i, ∀ t ≥ 0, ∀ s ≥ 0, Ψ (t+s) x = Ψ t (Ψ s x)) := by
    obtain ⟨γ,p,hp,hper,htr,he⟩ := hcycles i
    rw [he]
    exact periodic_chains hp hper htr
  refine chain_limit_properties (Φ := fun _ => Ψ) hD hL hLD hsub (fun i => (H i).1)
    (fun i => (H i).2.1) (fun i => (H i).2.2) hΨ ?_ hlim
  intro T _ ε he
  exact Eventually.of_forall fun _ _ _ _ _ => by rwa [dist_self]

end CQL.NestedDisks
