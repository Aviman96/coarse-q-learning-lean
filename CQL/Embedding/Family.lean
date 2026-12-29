module

public import CQL.Embedding.Spectrum
public import CQL.Embedding.Objective

/-!
# An open family of deterministic decision trees on exactly n classes

December 24, Corollary E.3, lines 5521–5534 and 5551–5553. The threshold
is uniform over all parameters in the family. The asserted part of the
transfer here is uniqueness and instability of the actual two derivatives.
-/

@[expose] public section
noncomputable section

namespace CQL.Embedding
open Cycling.Robust Probability MeasureTheory
variable {k : ℕ}

/-- All reduced parameters are realized with deterministic rewards. The
support fixes the physical menus, labels and implementation. -/
def Deterministic (T : ReducedTree (Labels k)) : Prop :=
  TableRelabel (Objective.canonical T).reducedTree T (Objective.canonicalLabels T) ∧
  (∀ i, (Objective.rewards T).law i = Measure.dirac (T.parameters.payoff i)) ∧
  RewardMoments (Objective.canonical T) (Objective.rewards T) (∑ i, T.parameters.payoff i ^ 2) ∧
  ∀ ω : Menu T.support,
    (Objective.canonical T).mass (Objective.row T ω) = T.parameters.mass ω ∧
    ∀ s : Labels k, ∀ hs : s ∈ ω.val,
      representatives (Objective.canonical T).classOf (Objective.row T ω) s = {⟨ω,⟨s,hs⟩⟩}

theorem deterministic (T : ReducedTree (Labels k)) : Deterministic T :=
  ⟨Objective.canonical_reduction T, fun _ => rfl, Objective.canonical_moments T,
    fun ω => ⟨Objective.mass_row T ω, Objective.one_representative T ω⟩⟩

theorem family (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (Labels (n - 3)) = n ∧
    ∃ V : Set (Parameters (fixed (n - 3))), IsOpen V ∧ V.Nonempty ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ p ∈ V,
        Deterministic (enlarged p) ∧ ∀ β ≥ b,
          (∃! v, IsSVE (enlarged p) β v) ∧
          ∀ v, IsSVE (enlarged p) β v → BothUnstable p β v := by
  obtain ⟨U, hU, hp, b, hb, hall⟩ := uniform_instability
  obtain ⟨ho, hne⟩ := open_family (n - 3) hU hp
  exact ⟨card_labels_sub n hn, _, ho, hne, b, hb, fun p h =>
    ⟨deterministic _, hall (n - 3) p h⟩⟩

end CQL.Embedding
