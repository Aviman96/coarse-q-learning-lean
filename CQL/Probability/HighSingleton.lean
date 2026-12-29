module

public import CQL.Dynamics.HighSingleton
public import CQL.Probability.CorrectiveConvergence

/-! D.4.p3 for the actual objective harmonic process. The original, unshifted
table is recovered from the observed objective model by removing the common shift. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory CQL.HighSingleton
open scoped Topology
namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- The fixed physical alternative law, retained initial values and pseudocounts
are those of D.2. The cutoff is checked on the actual unshifted base tree. -/
theorem ObjectiveSampling.highSingleton_convergence (sample : ObjectiveSampling D R X P β κ v₀)
    (moments : RewardMoments D R M₂) (z : ℝ) (h : Assumptions (shift D.reducedTree (-z)))
    (hz : cutoff (shift D.reducedTree (-z)) h < z) :
    ∃ v : Valuation D.ActiveClass, IsSVE D.reducedTree β v ∧
      (∀ u, IsSVE D.reducedTree β u → u = v) ∧
      ∀ᵐ x ∂P, Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 (v,propensity D.reducedTree β v)) := by
  apply sample.corrective_harmonic_convergence moments
  have hc := covarianceOnBox (shift D.reducedTree (-z)) h ((covarianceCutoff_le_cutoff _ h).trans_lt hz) β
  simpa only [undo] using hc

end CQL.Probability
