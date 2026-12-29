module

public import CQL.JointCycle.Assembled

/-! # The literal centered tree in the two physical charts -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {K : Set Joint} {w γ : ℝ → Joint} {z : Joint} {p : ℝ → ℝ × ℝ}

theorem centered_statistic_eq (β : Sensitivity) :
    centeredTable.plane (shares β 0) = (frequencies,0) := by
  have he : IsSVE centeredTable.tree β 0 := isSVE_zero (3/2) β
  rw [← equilibrium_statistic he,centeredTable_tree,baseTree,propensity_zero]
  simp [jointToSufficient]

theorem centered_off_stable (hb : (8:ℝ) < β) :
    (∀ w : ℝ → Joint, IsJointTrajectoryOn baseTree β w (Ici 0) →
      (¬ Tendsto w atTop (𝓝 (0,frequencies))) →
      ∃ η : ℝ → Joint, ∃ T > (0:ℝ), IsJointTrajectoryOn baseTree β η univ ∧
        Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ realTimeLimits w = range η) ∧
    (∀ w : ℝ → Joint, IsSufficientTrajectoryOn baseTree β w (Ici 0) →
      (¬ Tendsto w atTop (𝓝 (frequencies,0))) →
      ∃ η : ℝ → Joint, ∃ T > (0:ℝ), IsSufficientTrajectoryOn baseTree β η univ ∧
        Function.Periodic η T ∧ (∃ t s, η t ≠ η s) ∧ realTimeLimits w = range η) := by
  have h := (centered_full_cycle β hb).2.planar.toSourceData
  constructor
  · intro w hw hn
    apply h.full_joint hw
    rw [centeredTable_tree,baseTree,propensity_zero]
    exact hn
  · intro w hw hn
    obtain ⟨η,T,hT,hd,hper,hne,_,he⟩ := h.full_statistic hw
      (by rw [centered_statistic_eq]; exact hn)
    exact ⟨η,T,hT,hd,hper,hne,he⟩

end CQL.Cycling.Robust
