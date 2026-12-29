module

public import CQL.MinimumSizes.Extension
public import CQL.Dynamics.CompleteJointTrajectory
public import CQL.Dynamics.TwoMenuJoint
public import CQL.Dynamics.NormalizedLimits

/-! # Complete bounded histories for both flows -/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

open Set Filter
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity}

theorem normalized_history {L : Set (Valuation S)} (h : IsNormalizedChainSet T β L)
    {p : Valuation S} (hp : p ∈ L) :
    ∃ z : ℝ → Valuation S, z 0 = p ∧ (∀ t, z t ∈ L) ∧ IsNormalizedTrajectoryOn T β z univ ∧
      ∃ M, ∀ t, ‖z t‖ ≤ M := by
  obtain ⟨z,hz,hm,ht⟩ := complete_normalized h.invariant hp
  obtain ⟨M,hM⟩ := h.compact.exists_bound_of_continuousOn (continuous_id.continuousOn (s := L))
  exact ⟨z,hz,hm,ht,M,fun t => hM _ (hm t)⟩

theorem joint_history {L : Set (Valuation S × Valuation S)} (h : IsJointChainSet T β L)
    {p : Valuation S × Valuation S} (hp : p ∈ L) :
    ∃ z : ℝ → Valuation S × Valuation S, z 0 = p ∧ (∀ t, z t ∈ L) ∧
      IsJointTrajectoryOn T β z univ ∧ ∃ M, ∀ t, ‖z t‖ ≤ M := by
  obtain ⟨z,hz,hm,ht⟩ := exists_complete_joint_trajectory h.domain h.invariant hp
  obtain ⟨M,hM⟩ := h.compact.exists_bound_of_continuousOn (continuous_id.continuousOn (s := L))
  exact ⟨z,hz,hm,ht,M,fun t => hM _ (hm t)⟩

end CQL.MinimumSizes
