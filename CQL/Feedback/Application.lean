module

public import CQL.Feedback.Rows
public import CQL.Feedback.Singleton
public import CQL.Feedback.Primitives
public import CQL.Dynamics.PayoffBoxAttraction
public import CQL.Probability.CorrectiveConvergence

/-!
# From signs on the relative interior to convergence

24 December, §3.4, lines 791–829, and Appendix D.1, lines 4167–4284.
The estimates apply to trajectories started outside the payoff box. Both
fields and the stochastic conclusion refer to the same fixed sensitivity.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Feedback

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity}

/-- The hypothesis in line 791 implies all of Theorem 4, both global stability
statements of D.2 and the sharp in-box contraction for normalized trajectories. -/
theorem dynamics
    (h : ∀ v ∈ intrinsicInterior ℝ (payoffBox T),
      ∀ s r : S, s ≠ r → payoffCrowdingCovariance T β v s r ≤ 0) :
    (∃ p : Valuation S, IsSVE T β p ∧ (∀ v, IsSVE T β v → v = p) ∧
      (normalizedDrift T β p = 0 ∧
        GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) p) ∧
      (p, propensity T β p) ∈ jointStateDomain S ∧ jointDrift T β (p, propensity T β p) = 0 ∧
      GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β)
        (p, propensity T β p)) ∧
    ∀ v u : ℝ → Valuation S, v 0 ∈ payoffBox T → u 0 ∈ payoffBox T →
      IsNormalizedTrajectoryOn T β v (Ici 0) → IsNormalizedTrajectoryOn T β u (Ici 0) →
      ∀ t ≥ (0 : ℝ), ‖v t - u t‖ ≤ Real.exp (-t) * ‖v 0 - u 0‖ :=
  ((covarianceOnBox_iff T β).mpr h).correctiveDynamics

/-- On every normalized solution, including arbitrary finite starts, the
distance term in (D.6) decays. It vanishes identically for starts in K. -/
theorem normalizedPath (hc : CovarianceOnBox T β) {p : Valuation S} (hp : IsSVE T β p)
    {v : ℝ → Valuation S} (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    (∀ t ≥ 0, ‖v t - p‖ ≤ Real.exp (-t) * (‖v 0 - p‖ +
      2 * assessmentDamping T β * Metric.infDist (v 0) (payoffBox T) * t)) ∧
    Tendsto (fun t => Metric.infDist (v t) (payoffBox T)) atTop (𝓝 0) ∧
    (v 0 ∈ payoffBox T → MapsTo v (Ici 0) (payoffBox T)) ∧
    Tendsto v atTop (𝓝 p) := by
  have hd : ∀ t ≥ 0, ∀ s, HasDerivWithinAt (fun u => v u s)
      (1 * (assessment T β (v t) s - v t s)) (Ici 0) t := by
    intro t ht s
    rw [one_mul]
    exact hasDerivWithinAt_pi.mp (hv t ht) s
  have hr : ∀ t ≥ (0 : ℝ), ∀ _i : S, (1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 :=
    fun _ _ _ => ⟨le_rfl, le_rfl⟩
  obtain ⟨ha, hi⟩ := hv.payoffBox_attraction_invariance
  refine ⟨fun t ht => ?_, ha, hi, hc.valuation_tendsto_of_rates hp one_pos hd hr⟩
  simpa only [infDist_payoffBox_eq_norm, neg_mul, one_mul, mul_one] using
    hc.valuation_error_le hp one_pos hd hr ht

/-- A common positive floor and finite ceiling along the given joint
trajectory. The explicit estimate uses no pathwise bound on the time
to enter K. Frequency convergence follows from the actual filter equation. -/
theorem jointPath (hc : CovarianceOnBox T β) {p : Valuation S} (hp : IsSVE T β p)
    {z : ℝ → Valuation S × Valuation S} (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    (∃ a > 0, ∃ b > 0, ∀ t ≥ 0,
      (∀ s, a ≤ propensity T β (z t).1 s / (z t).2 s ∧
        propensity T β (z t).1 s / (z t).2 s ≤ b) ∧
      Metric.infDist (z t).1 (payoffBox T) ≤
        Real.exp (-(a*t)) * Metric.infDist (z 0).1 (payoffBox T) ∧
      ‖(z t).1 - p‖ ≤ Real.exp (-(a*t)) * (‖(z 0).1 - p‖ +
        2 * b * assessmentDamping T β * Metric.infDist (z 0).1 (payoffBox T) * t)) ∧
    Tendsto (fun t => Metric.infDist (z t).1 (payoffBox T)) atTop (𝓝 0) ∧
    ((z 0).1 ∈ payoffBox T → MapsTo (fun t => (z t).1) (Ici 0) (payoffBox T)) ∧
    Tendsto z atTop (𝓝 (p, propensity T β p)) := by
  have h0 := hz.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)
  obtain ⟨ρ, hρ, a, ha, b, hb, hr⟩ := exists_jointRate_bounds_near T β (z 0) h0
  have bounds := hr z hz (by simpa only [dist_self] using hρ)
  have hd : ∀ t ≥ 0, ∀ s, HasDerivWithinAt (fun u => (z u).1 s)
      (propensity T β (z t).1 s / (z t).2 s * (assessment T β (z t).1 s - (z t).1 s))
      (Ici 0) t := fun _ ht i => (jointTrajectory_deriv_coords hz.2 ht i).1
  obtain ⟨hat, hi⟩ := hz.payoffBox_attraction_invariance
  have hv := hc.valuation_tendsto_of_rates hp ha hd bounds
  refine ⟨⟨a, ha, b, hb, fun t ht => ⟨bounds t ht, ?_, ?_⟩⟩, hat, hi,
    hz.tendsto_of_valuation_tendsto hv⟩
  · exact infDist_payoffBox_le_exp ha hd (fun t ht i => (bounds t ht i).1) ht
  · simpa only [infDist_payoffBox_eq_norm, neg_mul] using hc.valuation_error_le hp ha hd bounds ht

open MeasureTheory Probability

/-- A single equilibrium for both deterministic dynamics and the physical
harmonic recursion. For each fixed experiment and prior the observed
valuation and retained frequency converge jointly almost surely. -/
theorem physicalConvergence
    {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
    (sample : ObjectiveSampling D R X P β κ v₀) (moments : RewardMoments D R M₂)
    (h : ∀ v ∈ intrinsicInterior ℝ (payoffBox D.reducedTree),
      ∀ s r, s ≠ r → payoffCrowdingCovariance D.reducedTree β v s r ≤ 0) :
    ∃ p : Valuation D.ActiveClass, IsSVE D.reducedTree β p ∧
      (∀ v, IsSVE D.reducedTree β v → v = p) ∧
      GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn D.reducedTree β) p ∧
      GloballyAsymptoticallyStable (jointStateDomain D.ActiveClass)
        (IsJointTrajectoryOn D.reducedTree β) (p, propensity D.reducedTree β p) ∧
      ∀ᵐ x ∂P, Tendsto (jointObservationState D X κ v₀ x) atTop
        (𝓝 (p, propensity D.reducedTree β p)) := by
  obtain ⟨p, hp, hu, ⟨_, hn⟩, _, _, hj⟩ := (dynamics h).1
  exact ⟨p, hp, hu, hn, hj, sample.joint_converges_of_global_stability moments hj⟩

end CQL.Feedback
