module

public import CQL.Dynamics.HighShift
public import CQL.Probability.CorrectiveConvergence

/-!
# Physical learning after a high singleton shift

24 December, Main Theorem 5(i) and D.4. Evaluate the December cutoff
on the unshifted version of the sampled tree. Preserve the active labels,
stationary sampling law, signed observations and retained priors.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Topology CQL.HighSingleton
namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- Convergence to the unique joint equilibrium above the common threshold. -/
theorem ObjectiveSampling.highShift_convergence (sample : ObjectiveSampling D R X P β κ v₀)
    (moments : RewardMoments D R M₂) (z : ℝ) (h : Assumptions (shift D.reducedTree (-z)))
    (hz : highShiftCutoff (shift D.reducedTree (-z)) h < z) :
    ∃ v : Valuation D.ActiveClass, IsSVE D.reducedTree β v ∧
      (∀ u, IsSVE D.reducedTree β u → u = v) ∧
      ∀ᵐ x ∂P, Tendsto (jointObservationState D X κ v₀ x) atTop
        (𝓝 (v, propensity D.reducedTree β v)) := by
  apply sample.corrective_harmonic_convergence moments
  have hc := covarianceOnBox (shift D.reducedTree (-z)) h
    ((covarianceCutoff_le_highShiftCutoff _ h).trans_lt hz) β
  simpa only [undo] using hc

end CQL.Probability
