module

public import CQL.TransverseEscape.PhysicalExit
public import CQL.TransverseEscape.Flow
public import CQL.TransverseEscape.Lyapunov
public import CQL.TransverseEscape.PhysicalCovariance
public import CQL.TransverseEscape.StoppedMoments
public import CQL.TransverseEscape.Weighted

/-!
# Escape from an unstable SVE

December 24, Appendix A, lines 2553–2671.
For the physical harmonic process, construct the transverse chart and
prove the uniform conditional exit bound at every unstable equilibrium.
A fixed-date residence event is null by upward convergence of conditional
expectations. At a fixed sensitivity the equilibrium fiber is finite, so
the exclusions for the sufficient state and the retained valuations hold
on one common event.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open MeasureTheory Filter Set Probability Avoidance ExpandingVariation GenericSelection
open scoped Topology

variable {I S Ω : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    [MeasurableSpace I] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel I S} {R : RewardLaws I} {X : Draws Ω I S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- A common event for the whole fiber at this sensitivity. -/
theorem simultaneous_escape (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∀ v, IsSVE D.reducedTree β v → expanding D.reducedTree β v →
      (¬ Tendsto (fun n => physicalState D X κ v₀ n x) atTop
        (𝓝 (stationary D.reducedTree β v))) ∧
      ¬ Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v) :=
  ae_avoid_unstable_of_positiveExit h (fun _ hv he => positive_exit h hm hv he)

/-- The probability of convergence of the sufficient state to any
unstable member of the stationary fiber is zero. -/
theorem physical_limit_null (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    P {x | ∃ v, IsSVE D.reducedTree β v ∧ expanding D.reducedTree β v ∧
      Tendsto (fun n => physicalState D X κ v₀ n x) atTop
        (𝓝 (stationary D.reducedTree β v))} = 0 :=
  physical_unstable_null_of_positiveExit h (fun _ hv he => positive_exit h hm hv he)

/-- Every possible retained valuation limit on one common event is
an SVE with no eigenvalue of positive real part. -/
theorem avoids_all (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∀ v : Valuation D.ActiveClass,
      Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v) →
      IsSVE D.reducedTree β v ∧ ¬ expanding D.reducedTree β v :=
  avoids_all_of_positiveExit h hm (fun _ hv he => positive_exit h hm hv he)

/-- Nullity of the unstable limit event for retained valuations. -/
theorem unstable_limit_null (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    P {x | ∃ v, IsSVE D.reducedTree β v ∧ expanding D.reducedTree β v ∧
      Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} = 0 :=
  unstable_null_of_positiveExit h hm (fun _ hv he => positive_exit h hm hv he)

/-- In the original labels the same exclusion applies to every limit
whose restriction to the active classes would be an unstable SVE.
No condition on the limiting inactive entries is needed. -/
theorem original_limit_null (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    P {x | ∃ v : Valuation S, IsSVE D.reducedTree β (D.restrictValuation v) ∧
      expanding D.reducedTree β (D.restrictValuation v) ∧
      Tendsto (fun n => pathValue X κ v₀ n x) atTop (𝓝 v)} = 0 := by
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [simultaneous_escape h hm] with x hx
  rintro ⟨v, hv, he, ht⟩
  exact (hx _ hv he).2 (tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mp ht s.val)

end CQL.TransverseEscape
