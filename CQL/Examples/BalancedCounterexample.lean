module

public import CQL.Examples.BalancedOrbit
public import CQL.Examples.BalancedPeriodic

/-!
# Failure of normalized global convergence on a balanced tree

December I.1. The conclusion holds for every sufficiently large finite
sensitivity on the specified tree. Neither the initial valuation nor the
period is required to remain fixed as sensitivity varies.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample
open Set Filter
open scoped Topology

theorem normalized_counterexample :
    ∃ B > (0:ℝ), ∀ β : Sensitivity, B < (β : ℝ) →
      (∃ v : ℝ → Valuation (Fin 3), IsNormalizedTrajectoryOn tree β v univ ∧
        (∃ P > (0:ℝ), Function.Periodic v P) ∧ (∃ t, v t ≠ v 0) ∧
        ∀ p, ¬ Tendsto v atTop (𝓝 p)) ∧
      ∀ p, ¬ GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn tree β) p := by
  obtain ⟨δ,hδ,h⟩ := periodic_gap
  exact ⟨1/δ,one_div_pos.mpr hδ,counterexample_of_small_damping hδ h⟩

end CQL.Examples.BalancedExample
