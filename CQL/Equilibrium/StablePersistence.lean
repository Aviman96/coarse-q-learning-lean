module

public import CQL.Dynamics.LocalContractionStability
public import CQL.Equilibrium.CoveredPersistence
import Mathlib.Tactic.Linarith

/-!
# Stable finite-sensitivity branches at strict and covered equilibria

Theorem B.6 and Corollary B.7, Appendix B, lines 1166–1256, physical p. 62.
Article Theorem 2, lines 585–618, physical p. 16. The valuation neighborhood
and sensitivity threshold are fixed for the entire branch. Both dynamical
stability assertions refer to the same finite-sensitivity fixed points.
-/

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped NNReal Topology
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {u : Valuation S}

/-- Spatial local exponential stability in both fields follows from the same
ambient contraction ball, even when it extends beyond the payoff box. -/
theorem IsSVE.localExponential_on_both_of_contraction {β : Sensitivity} {z : Valuation S}
    (hz : IsSVE T β z) {r : ℝ} (hr : 0 < r) (hin : z ∈ ball u (r/2))
    {q : ℝ≥0} (hq : q < 1) (hL : LipschitzOnWith q (assessment T β) (closedBall u r)) :
    LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) z ∧
      LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (z,propensity T β z) := by
  have near : closedBall z (r/2) ⊆ closedBall u r :=
    closedBall_subset_closedBall' (by linarith [mem_ball.mp hin])
  exact ⟨hz.normalized_localExponential_of_contraction (half_pos hr) hq (hL.mono near),
    hz.joint_localExponential_of_contraction (half_pos hr) hq (hL.mono near)⟩

/-- One neighborhood and one high-sensitivity branch with local uniqueness,
exponential approximation and spatial local exponential stability in both ODEs. -/
def HasStableSVEBranch (T : ReducedTree S) (u : Valuation S) : Prop :=
  ∃ U : Set (Valuation S), U ∈ 𝓝 u ∧ ∃ β₀ : Sensitivity, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∃ z : Sensitivity → Valuation S, Tendsto z atTop (𝓝 u) ∧ ∀ β ≥ β₀,
      z β ∈ U ∧ IsSVE T β (z β) ∧ (∀ w ∈ U, IsSVE T β w → w = z β) ∧
      ‖z β-u‖ ≤ C * Real.exp (-((β:ℝ)*η)) ∧
      LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) (z β) ∧
      LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (z β,propensity T β (z β))

theorem HasContractingSVEBranch.stable (h : HasContractingSVEBranch T u) : HasStableSVEBranch T u := by
  obtain ⟨r,hr,b,C,η,hC,hη,z,hz,h⟩ := h
  refine ⟨ball u r,ball_mem_nhds u hr,b,C,η,hC,hη,z,hz,fun β hβ => ?_⟩
  obtain ⟨hin,heq,huni,herr,hL⟩ := h β hβ
  exact ⟨ball_subset_ball (by linarith) hin, heq, fun w hw => huni w (ball_subset_closedBall hw),
    herr, heq.localExponential_on_both_of_contraction hr hin (by norm_num) hL⟩

/-- Theorem B.6, with the same stable branch supplying Main Theorem 2(ii). -/
theorem IsStrictVE.closestPersistence (hs : IsStrictVE T u) :
    (IsLSVE T u ↔ IsClosestConsistent T u) ∧ (IsClosestConsistent T u → HasStableSVEBranch T u) := by
  refine ⟨hs.isLSVE_iff_closestConsistent,fun hc => ?_⟩
  obtain ⟨a,ha,hu⟩ := hs.exists_uniqueClosestWinner
  exact HasContractingSVEBranch.stable (ha.exists_contracting_branch hu hc)

/-- Article Theorem 2, including convergence and both stability statements for
the unique finite-sensitivity SVE in the single specified neighborhood. -/
theorem IsStrictVE.mainTheorem2 (hs : IsStrictVE T u) :
    (IsLSVE T u ↔ IsClosestConsistent T u) ∧
    (IsClosestConsistent T u → ∃ U : Set (Valuation S), U ∈ 𝓝 u ∧
      ∃ β₀ : Sensitivity, ∃ z : Sensitivity → Valuation S, Tendsto z atTop (𝓝 u) ∧
        ∀ β ≥ β₀, z β ∈ U ∧ IsSVE T β (z β) ∧ (∀ w ∈ U, IsSVE T β w → w = z β) ∧
          LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) (z β) ∧
          LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (z β,propensity T β (z β))) := by
  refine ⟨hs.closestPersistence.1,fun hc => ?_⟩
  obtain ⟨U,hU,b,_,_,_,_,z,hz,h⟩ := hs.closestPersistence.2 hc
  refine ⟨U,hU,b,z,hz,fun β hβ => ?_⟩
  obtain ⟨hin,heq,hu,_,hst⟩ := h β hβ
  exact ⟨hin,heq,hu,hst⟩

/-- B.7.p1–p2 use only menu-wise strictness and selection of every class somewhere. -/
theorem IsStrictSelector.stablePersistence_of_covers {a : Selector T.support}
    (ha : IsStrictSelector T.support u a) (hve : IsVE T u (pureProfile a)) (hc : CoversClasses a) :
    IsLSVE T u ∧ HasStableSVEBranch T u := by
  obtain ⟨h,branch⟩ := ha.isLSVE_and_branch_of_covers hve hc
  exact ⟨h,branch.stable⟩

/-- B.7.p3 allows arbitrary other supported menus alongside all singletons. -/
theorem stablePersistence_of_fullSingletons (hs : ∀ s : S, {s} ∈ T.support.menus)
    (hm : MenuWiseStrict T.support u) (hve : u ∈ veSet T) : IsLSVE T u ∧ HasStableSVEBranch T u := by
  obtain ⟨h,branch⟩ := isLSVE_and_branch_of_fullSingletons hs hm hve
  exact ⟨h,branch.stable⟩

end CQL
