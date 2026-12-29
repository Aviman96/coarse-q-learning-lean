module

public import CQL.Wine.Physical
public import CQL.Embedding.Objective

/-!
# An explicit physical realization of Figure 2

One arm per incidence gives the two competitive alternatives and two
different singleton alternatives. This witness has deterministic payoffs.
The preceding learning theorems allow every physical realization with
the specified reduced means and the maintained moment assumptions.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open MeasureTheory Probability CQL.Embedding
open Cycling.Robust.Attainment.Sampling

theorem realization (z : ℝ) :
    Fintype.card (Objective.Arms (tree z)) = 4 ∧
    TableRelabel (Objective.canonical (tree z)).reducedTree (tree z)
      (Objective.canonicalLabels (tree z)) ∧
    RewardMoments (Objective.canonical (tree z)) (Objective.rewards (tree z))
      (∑ i, (tree z).parameters.payoff i ^ 2) ∧
    (∀ i, ((Objective.rewards (tree z)).law i) =
      Measure.dirac ((tree z).parameters.payoff i)) ∧
    ∀ ω : Menu support,
      (Objective.canonical (tree z)).mass (Objective.row (tree z) ω) = 1/3 ∧
      ∀ i : Label, ∀ hi : i ∈ ω.val,
      representatives (Objective.canonical (tree z)).classOf (Objective.row (tree z) ω) i =
        {⟨ω,⟨i,hi⟩⟩} := by
  refine ⟨?_, Objective.canonical_reduction _, Objective.canonical_moments _, fun _ => rfl,
    fun ω => ⟨Objective.mass_row (tree z) ω, Objective.one_representative (tree z) ω⟩⟩
  change Fintype.card (Incidence support) = 4
  decide

theorem realized_draws (z : ℝ) (β : Sensitivity) (κ : Prior Label) (v₀ : Valuation Label) :
    letI : MeasurableSpace (Objective.Arms (tree z)) := ⊤
    ∃ X : Draws (Space (Objective.Arms (tree z))) (Objective.Arms (tree z)) Label,
      ObjectiveSampling (Objective.canonical (tree z)) (Objective.rewards (tree z))
        X (law (Objective.Arms (tree z))) β κ v₀ ∧
      ∀ᵐ x ∂law (Objective.Arms (tree z)), ∃ v, IsSVE (tree z) β v ∧
        Outcome (Objective.canonical (tree z)) X κ v₀ (Objective.canonicalLabels (tree z)) z β v x := by
  let : MeasurableSpace (Objective.Arms (tree z)) := ⊤
  obtain ⟨X,hX⟩ := Objective.sampling (tree z) (uniformKernel (Objective.label (tree z))) β κ v₀
  exact ⟨X,hX,physical_convergence hX (Objective.canonical_moments _) (Objective.canonical_reduction _)⟩

end CQL.Wine
