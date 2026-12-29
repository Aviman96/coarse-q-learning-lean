module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Bases

/-! ## Fixed-window tracking and limits of a real-time path

These predicates keep the real-time and discrete witnesses separate, as required
by Proposition A.5, Appendix lines 319–330. The internal chain condition tests
each orbit segment at every intermediate time.
-/

@[expose] public section
open Filter Set
open scoped Topology
namespace CQL
variable {E : Type*} [MetricSpace E]

/-- Limits along strictly increasing subsequences of the discrete history. -/
def subsequentialLimits (z : ℕ → E) : Set E :=
  {p | ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (fun n => z (j n)) atTop (𝓝 p)}

/-- Limits along real times tending to positive infinity. -/
def realTimeLimits (Z : ℝ → E) : Set E :=
  {p | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (fun n => Z (t n)) atTop (𝓝 p)}

/-- Approximation by the orbit from the current point, uniformly on every bounded forward window. -/
def TracksAllWindows (Φ : ℝ → E → E) (Z : ℝ → E) : Prop :=
  ∀ T > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ t in atTop, ∀ h ∈ Icc 0 T, dist (Z (t+h)) (Φ h (Z t)) < ε

/-- Finite internal chains with arbitrarily small errors and prescribed positive minimum times. -/
def InternallyChainTransitive (Φ : ℝ → E → E) (K : Set E) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, ∀ ε > (0:ℝ), ∀ T > (0:ℝ),
    ∃ n : ℕ, 0 < n ∧ ∃ nodes : ℕ → E, ∃ duration : ℕ → ℝ,
      nodes 0 = p ∧ nodes n = q ∧ (∀ i ≤ n, nodes i ∈ K) ∧ ∀ i < n, T ≤ duration i ∧
        (∀ h ∈ Icc (0:ℝ) (duration i), Φ h (nodes i) ∈ K) ∧
        dist (Φ (duration i) (nodes i)) (nodes (i+1)) < ε

theorem mem_realTimeLimits_iff_mapClusterPt {Z : ℝ → E} {p : E} :
    p ∈ realTimeLimits Z ↔ MapClusterPt p atTop Z := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨t,ht,hp⟩
    exact hp.mapClusterPt.of_comp ht
  · obtain ⟨t,hp,ht⟩ := h.exists_seq_tendsto
    exact ⟨t,ht,hp⟩

end CQL
