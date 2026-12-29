module

public import CQL.Avoidance.PhysicalTest
public import CQL.Probability.CalendarCalibration
public import CQL.Probability.CalendarEuler

/-!
# Avoidance of one expanding equilibrium

The observation sees a single expanding mode. Its complement may
include repeated eigenvalues and neutral modes. Convergence of the
valuation alone supplies the required joint limit by calibration.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter Isolation MeasureTheory ProbabilityTheory Probability Metric
open scoped Topology RealInnerProductSpace
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

variable (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    {v : Valuation D.ActiveClass} {z : ℂ}

include h hm
theorem avoid_stationary (hv : IsSVE D.reducedTree β v)
    (hz : z ∈ (normalizedJacobian D.reducedTree β v).charpoly.aroots ℂ) (hr : 0 < z.re) :
    ∀ᵐ x ∂P, ¬ Tendsto (fun n => physicalState D X κ v₀ n x) atTop
      (𝓝 (stationary D.reducedTree β v)) := by
  let := D.reducedSupport.nonempty_class
  obtain ⟨L,i,m,b,r,hl,hi,hb,hr',he,hs⟩ := local_score hv hz hr
  obtain ⟨x,_⟩ := (show ∀ᵐ _ ∂P, True from Eventually.of_forall fun _ => trivial).exists
  have hc := positive_budget hm (X.arm 0 x)
  exact avoid_expanding
    ((stationary_smooth D.reducedTree β v).hasStrictFDerivAt_fderiv (by simp))
    hr he (state_known h) (fun k => (h.cumulativeInnovation_measurable hm k).mono
      (h.filtration.le k) le_rfl) (calendarEuler D X β κ v₀) (observed_step L)
    (physical_maximal h hm) hc (physical_test h hm L hi hs)
    hr' (mul_pos (pow_pos (norm_pos_iff.mpr hl) 2) hc) zero_lt_two hb

theorem avoid_fixed (hv : IsSVE D.reducedTree β v)
    (hz : z ∈ (normalizedJacobian D.reducedTree β v).charpoly.aroots ℂ) (hr : 0 < z.re) :
    ∀ᵐ x ∂P, ¬ Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v) := by
  filter_upwards [h.pathCalibration hm,avoid_stationary h hm hv hz hr] with x hx hn
  intro hu
  apply hn
  exact (contDiff_jointToSufficient.continuous.tendsto _).comp
    (hu.prodMk_nhds (hx.2 v hu).2.2.1)

end CQL.Avoidance
