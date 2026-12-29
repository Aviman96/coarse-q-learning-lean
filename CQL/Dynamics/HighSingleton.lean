module

public import CQL.Equilibrium.HighSingletonThreshold
public import CQL.Dynamics.CorrectiveFeedback

/-! Global convergence under sufficiently large singleton shifts in D.4 and
Main Theorem 5. The proof uses the previously verified D.2 on its full domains. -/
@[expose] public section
noncomputable section

open Set
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem covarianceOnBox (h : Assumptions T) {z : ℝ} (hz : covarianceCutoff T h < z) (β : Sensitivity) :
    CovarianceOnBox (shift T z) β := by
  intro v _ s r hsr
  obtain ⟨hp,hn⟩ := covariance_signs T h hz β v s r hsr
  by_cases co : (pairMenus T s r).Nonempty
  · exact (hp co).le
  · exact (hn co).le

/-- D.4.p1–p2 and Main.Th5.p1–p2: the stated common cutoff works for every finite
sensitivity, every admissible initial condition, and both actual vector fields. -/
theorem globalStability (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z) (β : Sensitivity) :
    ∃ p : Valuation S, IsSVE (shift T z) β p ∧ (∀ v, IsSVE (shift T z) β v → v = p) ∧
      GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn (shift T z) β) p ∧
      GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn (shift T z) β)
        (p,propensity (shift T z) β p) := by
  obtain ⟨⟨p,hp,hu,⟨_,hn⟩,_,_,hj⟩,_⟩ := (covarianceOnBox T h ((covarianceCutoff_le_cutoff T h).trans_lt hz) β).correctiveDynamics
  exact ⟨p,hp,hu,hn,hj⟩

end CQL.HighSingleton
