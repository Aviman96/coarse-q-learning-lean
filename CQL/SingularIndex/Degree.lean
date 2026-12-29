module

public import CQL.SingularIndex.Separation
import Mathlib.Tactic.FinCases

/-! # The existing equilibrium index of the actual eighteen-dimensional zero -/

@[expose] public section
noncomputable section
namespace CQL.SingularIndex
open WitnessTree WitnessJets SparseBox IndexSymmetry Filter
open scoped Topology

theorem origin_main (i : Fin 3) : origin (.inl i) = 0 := by
  fin_cases i <;> rfl

theorem residual_zero : residual origin = 0 := sub_eq_zero.mpr origin_sve

theorem reflect_project (v : State) : project (reflection v) = -project v := by
  ext <;> simp [project,weight]

theorem invariant (v : State) : comparison (reflection v) = comparison v := by
  ext s
  rcases s with i|a
  · change coord (quadratic k (project (reflection v))) i = coord (quadratic k (project v)) i
    rw [reflect_project,quadratic_neg]
  · simp [comparison,weight]

theorem index_vanishes : Degree.equilibriumIndex model 1 origin = 0 := by
  exact index_zero_of_comparison (reverseThree origin origin_main)
    (Degree.admissible model 1) comparison_smooth residual_zero comparison_zero
    separation (Eventually.of_forall invariant)

theorem isolated :
    ∃ r > (0:ℝ), ∀ v ∈ Metric.closedBall origin r, IsSVE model 1 v → v = origin := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp separation
  refine ⟨r,hr,fun v hv h₀ => h hv 0 ⟨le_rfl,zero_le_one⟩ ?_⟩
  have he : residual v = 0 := sub_eq_zero.mpr h₀
  simp [he]

end CQL.SingularIndex
