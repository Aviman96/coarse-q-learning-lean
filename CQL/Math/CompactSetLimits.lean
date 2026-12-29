module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sequences

/-!
# Compactness for sequences of nonempty compact subsets

For the chain-set argument of December 24, Appendix C, work in the compact
subtype of the common container. Express the Hausdorff convergence back in
the ambient metric, retaining both directions of approximation.
-/

@[expose] public section
open Set Filter TopologicalSpace
namespace CQL

/-- A sequence of nonempty compact subsets of a common compact set has
a Hausdorff-convergent subsequence with a nonempty compact limit there. -/
theorem exists_subseq_compact_limit {E : Type*} [MetricSpace E] {D : Set E} {K : ℕ → Set E}
    (hD : IsCompact D) (hne : ∀ n, (K n).Nonempty) (hcomp : ∀ n, IsCompact (K n))
    (hsub : ∀ n, K n ⊆ D) :
    ∃ (j : ℕ → ℕ) (L : Set E), StrictMono j ∧ L.Nonempty ∧ IsCompact L ∧ L ⊆ D ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        (∀ x ∈ K (j n), ∃ y ∈ L, dist x y < ε) ∧
        (∀ y ∈ L, ∃ x ∈ K (j n), dist x y < ε) := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let A (n : ℕ) : NonemptyCompacts D :=
    ⟨⟨Subtype.val ⁻¹' K n, ((hcomp n).isClosed.preimage continuous_subtype_val).isCompact⟩,
      by
        obtain ⟨x, hx⟩ := hne n
        exact ⟨⟨x, hsub n hx⟩, hx⟩⟩
  obtain ⟨B, j, hj, hlim⟩ := CompactSpace.tendsto_subseq A
  refine ⟨j, Subtype.val '' (B : Set D), hj, B.nonempty.image _,
    B.isCompact.image continuous_subtype_val, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with n hn
    have hab : Metric.hausdorffDist (A (j n) : Set D) B < ε := hn
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (A (j n)).nonempty B.nonempty (A (j n)).isCompact.isBounded B.isCompact.isBounded
    constructor
    · intro x hx
      have h : (⟨x, hsub _ hx⟩ : D) ∈ (A (j n) : Set D) := hx
      obtain ⟨y, hy, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt h hab hfin
      exact ⟨y, mem_image_of_mem _ hy, hd⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy hab hfin
      exact ⟨x, hx, hd⟩

end CQL
