module

public import CQL.PersistentFamily.Core

/-!
# Corollary E.3 for each n at least three

The support has exactly n active classes. The real parameter space
has one entry per available incidence and a relative open probability
simplex. The deterministic realization in the conclusion uses dirac
reward laws, with no randomized implementation of a class.
-/

@[expose] public section
noncomputable section
namespace CQL.Embedding
open Cycling Set Filter Probability MeasureTheory
open scoped Topology
universe w

theorem persistent_family (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (Labels (n - 3)) = n ∧
    ∃ V : Set (Parameters (fixed (n - 3))), IsOpen V ∧ V.Nonempty ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ p ∈ V,
        Deterministic (enlarged p) ∧ ∀ β ≥ b,
          (∃! v, IsSVE (enlarged p) β v) ∧
          (∀ v, IsSVE (enlarged p) β v → BothUnstable p β v) ∧
          PeriodicOutside (enlarged p) β ∧ PeriodicSampling.{w} p β ∧ Variation.{w} p β :=
  periodic_family_transfer uniform_core_periods n hn

end CQL.Embedding
