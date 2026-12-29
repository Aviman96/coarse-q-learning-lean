module

public import CQL.Avoidance.Hyperbolic

/-!
# Attainability and stochastic selection

At fixed sensitivity all neighborhoods and all stable targets have
the stated positive probabilities. A single null event suffices for
all unstable targets. No genericity assumption enters this assertion.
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

include h hm
theorem attainment_and_selection :
    (∀ v, IsSVE D.reducedTree β v →
      ∀ U ∈ 𝓝[jointStateDomain D.ActiveClass] (v,propensity D.reducedTree β v),
      ∀ N : ℕ, ∃ n > N, 0 < P {x | jointObservationState D X κ v₀ x n ∈ U}) ∧
    (∀ v, IsSVE D.reducedTree β v →
      LocallyAsymptoticallyStable (jointStateDomain D.ActiveClass)
        (IsJointTrajectoryOn D.reducedTree β) (v,propensity D.reducedTree β v) →
      0 < P {x | Tendsto (jointObservationState D X κ v₀ x) atTop
        (𝓝 (v,propensity D.reducedTree β v))}) ∧
    P {x | ∃ v, IsSVE D.reducedTree β v ∧ expanding D.reducedTree β v ∧
      Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)} = 0 :=
  ⟨fun _ hv _ hU => h.late_joint_entry_within hm hv hU,
    fun _ hv => h.positive_joint_selection hm hv,unstable_null h hm⟩

theorem no_limit_iff (hh : ∀ v, IsSVE D.reducedTree β v →
    HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian D.reducedTree β v))) :
    (∀ᵐ x ∂P, ¬ ∃ v, Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)) ↔
      (∀ v, IsSVE D.reducedTree β v →
        ¬ LocallyAsymptoticallyStable (jointStateDomain D.ActiveClass)
          (IsJointTrajectoryOn D.reducedTree β) (v,propensity D.reducedTree β v)) := by
  constructor
  · intro hn v hv hs
    have hu := (valuation_selection h hm hv (hh v hv)).mpr hs
    refine hu.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [hn] with x hx
    exact fun ht => hx ⟨v,ht⟩
  · intro ha
    apply no_limit_of_all_expanding h hm
    intro v hv
    exact not_not.mp fun he => ha v hv ((stable_iff_not_expanding hv (hh v hv)).mpr he)

end CQL.Avoidance
