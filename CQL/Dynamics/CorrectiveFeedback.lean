module

public import CQL.Dynamics.CorrectiveEquilibrium
public import CQL.Dynamics.CorrectiveValuations
public import CQL.Dynamics.JointRateBounds
import Mathlib.Tactic.Linarith

/-!
# Global stability of both actual corrective-feedback systems

Main Theorem 4, article lines 786–802 (physical PDF pp. 20–21), and Appendix D.2,
lines 1853–1962 (physical PDF pp. 70–71). Arbitrary joint paths use a box depending
on their start. One larger box and a common positive frequency floor cover all nearby
initial states for the Lyapunov estimate.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
variable {p : Valuation S} {z : ℝ → Valuation S × Valuation S}

private theorem joint_coords (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    ∀ t ≥ 0, ∀ i, HasDerivWithinAt (fun u => (z u).1 i)
      (propensity T β (z t).1 i/(z t).2 i * (assessment T β (z t).1 i-(z t).1 i)) (Ici 0) t :=
  fun _ ht i => (jointTrajectory_deriv_coords hz.2 ht i).1

theorem CovarianceOnBox.joint_tendsto (hc : CovarianceOnBox T β) (hp : IsSVE T β p)
    (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    Tendsto z atTop (𝓝 (p,propensity T β p)) := by
  have h0 : z 0 ∈ jointStateDomain S := hz.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  obtain ⟨ρ,hρ,a,ha,_,_,hr⟩ := exists_jointRate_bounds_near T β (z 0) h0
  exact hz.tendsto_of_valuation_tendsto (hc.valuation_tendsto_of_rates hp ha (joint_coords hz)
    (hr z hz (by simpa only [dist_self] using hρ)))

theorem CovarianceOnBox.joint_lyapunovStable (hc : CovarianceOnBox T β) (hp : IsSVE T β p) :
    LyapunovStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p) := by
  have heq : (p,propensity T β p) ∈ jointStateDomain S := ⟨mem_univ _,propensity_mem_positiveSimplex T β p⟩
  obtain ⟨ρ,hρ,a,ha,b,hb,hr⟩ := exists_jointRate_bounds_near T β _ heq
  let C := 1+2*b*assessmentDamping T β/a
  have hC : 0 < C := by dsimp [C]; have := assessmentDamping_nonneg T β; positivity
  apply joint_lyapunovStable_of_valuation_bound
  intro ε hε
  refine ⟨min ρ (ε/C),lt_min hρ (div_pos hε hC),fun q _ hq γ hinit hγ t ht => ?_⟩
  have hnear : dist (γ 0) (p,propensity T β p) < ρ := hinit ▸ hq.trans_le (min_le_left _ _)
  have he := hc.uniform_valuation_bound hp ha (joint_coords hγ) (hr γ hγ hnear) ht
  rw [hinit] at he
  have hdistv : dist q.1 p ≤ dist q (p,propensity T β p) := le_max_left _ _
  have hdε := (lt_div_iff₀ hC).mp (hdistv.trans_lt (hq.trans_le (min_le_right _ _)))
  rw [dist_eq_norm] at hdε ⊢
  apply he.trans_lt
  change C*‖q.1-p‖ < ε
  rwa [mul_comm C]

theorem CovarianceOnBox.joint_stable (hc : CovarianceOnBox T β) (hp : IsSVE T β p) :
    let q := (p,propensity T β p)
    q ∈ jointStateDomain S ∧ jointDrift T β q = 0 ∧
      GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) q := by
  have hf := propensity_mem_positiveSimplex T β p
  refine ⟨⟨mem_univ _,hf⟩,(jointDrift_eq_zero_iff T β p ⟨_,hf⟩).mpr ⟨hp,rfl⟩,hc.joint_lyapunovStable hp,
    fun q hq => ?_⟩
  obtain ⟨z,hz,hs,_⟩ := exists_unique_joint_forward T β q.1 ⟨q.2,hq.2⟩
  exact ⟨⟨z,hz,hs⟩,fun γ _ hγ => hc.joint_tendsto hp hγ⟩

/-- Deterministic D.2.p1–p4 with the same SVE and with both original trajectory domains. -/
theorem CovarianceOnBox.correctiveDynamics (hc : CovarianceOnBox T β) :
    (∃ p : Valuation S, IsSVE T β p ∧ (∀ v, IsSVE T β v → v = p) ∧
      (normalizedDrift T β p = 0 ∧ GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) p) ∧
      (p,propensity T β p) ∈ jointStateDomain S ∧ jointDrift T β (p,propensity T β p) = 0 ∧
      GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p)) ∧
    ∀ v u : ℝ → Valuation S, v 0 ∈ payoffBox T → u 0 ∈ payoffBox T →
      IsNormalizedTrajectoryOn T β v (Ici 0) → IsNormalizedTrajectoryOn T β u (Ici 0) →
      ∀ t ≥ (0 : ℝ), ‖v t-u t‖ ≤ Real.exp (-t)*‖v 0-u 0‖ := by
  obtain ⟨p,hp,hu⟩ := hc.existsUnique_isSVE
  exact ⟨⟨p,hp,hu,hc.normalized_stable hp,hc.joint_stable hp⟩,
    fun _ _ hv0 hu0 hv hu _ ht => hc.normalizedContraction hv0 hu0 hv hu ht⟩

/-- The two deterministic clauses printed in Main Theorem 4, with the corresponding
stationary joint point and the model's full domain of initial states. -/
theorem CovarianceOnBox.mainTheorem4 (hc : CovarianceOnBox T β) :
    ∃ p : Valuation S, IsSVE T β p ∧ (∀ v, IsSVE T β v → v = p) ∧
      (p,propensity T β p) ∈ jointStateDomain S ∧ jointDrift T β (p,propensity T β p) = 0 ∧
      GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p) := by
  obtain ⟨⟨p,hp,hu,_,hj⟩,_⟩ := hc.correctiveDynamics
  exact ⟨p,hp,hu,hj⟩

end CQL
