module

public import CQL.Dynamics.SufficientCoordinates
public import CQL.Examples.CyclingPlane

/-!
# Global attraction to the cycling example's affine plane

Appendix E, Theorem E.1(ii), lines 2795–2800, 2829–2852 (PDF pp. 82–83).
Every admissible sufficient-statistic initial condition has a unique global
forward solution. The three discrepancies decay exactly at rate one. The
distance estimate is to the part of the plane in the positive simplex.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL.Cycling

theorem exists_unique_forward_attracting_plane (β : Sensitivity)
    (w₀ : State) (h₀ : w₀ ∈ sufficientStateDomain Classes) :
    ∃ z : ℝ → State, z 0 = w₀ ∧ IsSufficientTrajectoryOn baseTree β z (Ici 0) ∧
      (∀ u, u 0 = w₀ → IsSufficientTrajectoryOn baseTree β u (Ici 0) → EqOn u z (Ici 0)) ∧
      (w₀ ∈ plane → MapsTo z (Ici 0) (plane ∩ sufficientStateDomain Classes)) ∧
      ∀ t ≥ 0, errors (z t) = Real.exp (-t) • errors w₀ ∧
        ‖z t - planePoint (project (z t))‖ = Real.exp (-t) * ‖errors w₀‖ ∧
        Metric.infDist (z t) (plane ∩ sufficientStateDomain Classes) ≤
          Real.exp (-t) * ‖errors w₀‖ := by
  obtain ⟨z, rfl, hz, hu⟩ := exists_unique_sufficient_forward baseTree β w₀ h₀
  exact ⟨z, rfl, hz, hu, fun hp _ ht => ⟨plane_invariant hz hp ht, hz.1 ht⟩,
    fun _ ht => ⟨errors_decay hz ht, norm_sub_planePoint_decay hz ht, infDist_plane_le hz ht⟩⟩

end CQL.Cycling
