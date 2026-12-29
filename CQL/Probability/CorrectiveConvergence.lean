module

public import CQL.Probability.JointStabilityTransfer
public import CQL.Dynamics.CorrectiveFeedback

/-! ## Almost-sure convergence under corrective feedback

Appendix D, Theorem D.2, lines 1853–1868 and 1956–1962 (physical pp. 70–71).
The covariance condition is required only on the closed payoff box, and
the process uses unprojected signed observations and the active-normalized frequency.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- The same unique SVE supplied by deterministic D.2 attracts the actual harmonic
valuation/frequency pair almost surely under the original objective law. -/
theorem ObjectiveSampling.corrective_harmonic_convergence (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) (hc : CovarianceOnBox D.reducedTree β) :
    ∃ v : Valuation D.ActiveClass, IsSVE D.reducedTree β v ∧
      (∀ u, IsSVE D.reducedTree β u → u=v) ∧
      ∀ᵐ x ∂P, Tendsto (jointObservationState D X κ v₀ x) atTop
        (𝓝 (v,propensity D.reducedTree β v)) := by
  obtain ⟨v,hv,hu,_,_,hg⟩ := hc.mainTheorem4
  exact ⟨v,hv,hu,h.joint_converges_of_global_stability hm hg⟩

end CQL.Probability
