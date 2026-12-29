module

public import CQL.Math.ChainPerturbation
public import CQL.Math.CompactSetLimits
import Mathlib.Tactic.Linarith

/-!
# Limits of compact invariant internally chain transitive sets

December 24, Lemma C.2 and Corollary C.3, pp. 72–74. For moving sets,
the compact container need not itself be invariant. For a fixed time, both
the limit set and its benchmark image are compact. Approximation from actual
perturbed preimages gives the reverse inclusion without using a backward flow.
-/

@[expose] public section
open Set Filter
namespace CQL

variable {E : Type*} [MetricSpace E] {D L : Set E} {Ψ : ℝ → E → E}

section Limit
variable {ι : Type*} {l : Filter ι} [l.NeBot] {Φ : ι → ℝ → E → E} {K : ι → Set E}

/-- Equality invariance passes to a compact Hausdorff limit. The benchmark
need only be continuous on the product of forward times and the compact container. -/
theorem image_eq_of_compact_limit (hD : IsCompact D) (hL : IsCompact L) (hLD : L ⊆ D)
    (hsub : ∀ i, K i ⊆ D)
    (hinv : ∀ i, ∀ t ≥ 0, Φ i t '' K i = K i)
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hclose : ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l,
      ∀ t ∈ Icc 0 T, ∀ x ∈ K i, dist (Φ i t x) (Ψ t x) < ε)
    (hlim : ∀ ε > (0:ℝ), ∀ᶠ i in l,
      (∀ x ∈ K i, ∃ y ∈ L, dist x y < ε) ∧ (∀ y ∈ L, ∃ x ∈ K i, dist x y < ε))
    (t : ℝ) (ht : 0 ≤ t) :
    Ψ t '' L = L := by
  have ht' : t ∈ Icc 0 (t+1) := ⟨ht, by linarith⟩
  have approx {ε : ℝ} (hε : 0 < ε) :=
    eventually_nearby_window hD hsub hΨ hclose (T := t+1) (by linarith) hε
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [← hL.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr, hsmall, hflow⟩ := approx hε
    obtain ⟨i, hi, hto, hfrom⟩ := (hflow.and (hlim r hr)).exists
    obtain ⟨u, hu, hux⟩ := hfrom x hx
    have hu' : Φ i t u ∈ K i := by
      rw [← hinv i t ht]
      exact mem_image_of_mem _ hu
    obtain ⟨y, hy, hvy⟩ := hto _ hu'
    have h := hi t ht' u hu x (hLD hx) hux
    rw [dist_comm] at h
    exact ⟨y, hy, by linarith only [h, hvy, hsmall, hε, dist_triangle (Ψ t x) (Φ i t u) y]⟩
  · intro y hy
    have hcont : ContinuousOn (Ψ t) L :=
      hΨ.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hLD hx⟩)
    rw [← (hL.image_of_continuousOn hcont).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr, hsmall, hflow⟩ := approx hε
    obtain ⟨i, hi, hto, hfrom⟩ := (hflow.and (hlim r hr)).exists
    obtain ⟨v, hv, hvy⟩ := hfrom y hy
    obtain ⟨u, hu, rfl⟩ : v ∈ Φ i t '' K i := by rwa [hinv i t ht]
    obtain ⟨x, hx, hux⟩ := hto u hu
    have h := hi t ht' u hu x (hLD hx) hux
    rw [dist_comm] at hvy
    refine ⟨Ψ t x, mem_image_of_mem _ hx, ?_⟩
    linarith only [h, hvy, hsmall, hε, dist_triangle y (Φ i t u) (Ψ t x)]

/-- Internal chain transitivity also passes to the limit. The compact
window depends on the minimum duration, independently of the given chains. -/
theorem chain_limit_properties (hD : IsCompact D) (hL : IsCompact L) (hLD : L ⊆ D)
    (hsub : ∀ i, K i ⊆ D)
    (hinv : ∀ i, ∀ t ≥ 0, Φ i t '' K i = K i)
    (hchain : ∀ i, InternallyChainTransitive (Φ i) (K i))
    (hadd : ∀ i, ∀ x ∈ K i, ∀ t ≥ 0, ∀ s ≥ 0, Φ i (t+s) x = Φ i t (Φ i s x))
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hclose : ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in l,
      ∀ t ∈ Icc 0 T, ∀ x ∈ K i, dist (Φ i t x) (Ψ t x) < ε)
    (hlim : ∀ ε > (0:ℝ), ∀ᶠ i in l,
      (∀ x ∈ K i, ∃ y ∈ L, dist x y < ε) ∧ (∀ y ∈ L, ∃ x ∈ K i, dist x y < ε)) :
    (∀ t ≥ 0, Ψ t '' L = L) ∧ InternallyChainTransitive Ψ L := by
  have inv := image_eq_of_compact_limit hD hL hLD hsub hinv hΨ hclose hlim
  have hmap (t : ℝ) (ht : 0 ≤ t) : MapsTo (Ψ t) L L := by
    intro x hx
    rw [← inv t ht]
    exact mem_image_of_mem _ hx
  refine ⟨inv, ?_⟩
  intro p hp q hq ε hε T hT
  obtain ⟨r, hr, hsmall, hflow⟩ :=
    eventually_nearby_window hD hsub hΨ hclose (T := 2*T) (by linarith) hε
  obtain ⟨i, hi, hto, hfrom⟩ := (hflow.and (hlim r hr)).exists
  obtain ⟨x, hx, hxp⟩ := hfrom p hp
  obtain ⟨y, hy, hyq⟩ := hfrom q hq
  have hc : InternalChain (Φ i) (K i) r (Ici T) x y := hchain i x hx y hy r hr T hT
  exact (hc.subdivide (hadd i) hr hT).transfer hsmall hmap hto
    (fun t ht u hu v hv => hi t ⟨hT.le.trans ht.1, ht.2⟩ u hu v (hLD hv)) hp hq hxp hyq

end Limit

/-- Subsequence form for a sequence of nonempty compact chain sets of different
flows. The approximation on each bounded time window is only required on the
corresponding chain set. No flow is required to preserve the entire container. -/
theorem exists_subseq_chain_limit {Φ : ℕ → ℝ → E → E} {K : ℕ → Set E}
    (hD : IsCompact D)
    (hne : ∀ n, (K n).Nonempty) (hcomp : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ D)
    (hinv : ∀ n, ∀ t ≥ 0, Φ n t '' K n = K n)
    (hchain : ∀ n, InternallyChainTransitive (Φ n) (K n))
    (hadd : ∀ n, ∀ x ∈ K n, ∀ t ≥ 0, ∀ s ≥ 0, Φ n (t+s) x = Φ n t (Φ n s x))
    (hΨ : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Ici 0 ×ˢ D))
    (hclose : ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      ∀ t ∈ Icc 0 T, ∀ x ∈ K n, dist (Φ n t x) (Ψ t x) < ε) :
    ∃ (j : ℕ → ℕ) (L : Set E), StrictMono j ∧ L.Nonempty ∧ IsCompact L ∧ L ⊆ D ∧
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        (∀ x ∈ K (j n), ∃ y ∈ L, dist x y < ε) ∧
        (∀ y ∈ L, ∃ x ∈ K (j n), dist x y < ε)) ∧
      (∀ t ≥ 0, Ψ t '' L = L) ∧ InternallyChainTransitive Ψ L := by
  obtain ⟨j, L, hj, hneL, hL, hLD, hlim⟩ := exists_subseq_compact_limit hD hne hcomp hsub
  refine ⟨j, L, hj, hneL, hL, hLD, hlim, ?_⟩
  exact chain_limit_properties (K := K ∘ j) (Φ := Φ ∘ j) hD hL hLD
    (fun n => hsub (j n)) (fun n => hinv (j n)) (fun n => hchain (j n))
    (fun n => hadd (j n)) hΨ (fun T hT ε hε => hj.tendsto_atTop.eventually
      (hclose T hT ε hε)) hlim

end CQL
