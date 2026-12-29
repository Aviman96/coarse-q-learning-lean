module

public import CQL.StandingModel.Clock
public import CQL.StandingModel.Windows
public import CQL.StandingModel.Visits
public import CQL.Probability.ObjectiveReward
public import CQL.Probability.ObservedProcess
public import CQL.Probability.JointLimitSet
public import CQL.Examples.CycleAttainmentSampling

/-! # The complete physical experiment and the corresponding observed process -/

@[expose] public section
noncomputable section
namespace CQL.StandingModel

open Set Filter
open scoped Topology
open MeasureTheory Probability Cycling.Robust.Attainment
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {R : RewardLaws A} {P : Measure Ω}
  [IsProbabilityMeasure P] {M₂ : ℝ} {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}

theorem realization [MeasurableSingletonClass A] [MeasurableSingletonClass S]
    (D : ObjectiveModel A S) (R : RewardLaws A) (β : Sensitivity)
    (κ : Prior S) (v₀ : Valuation S) :
    ∃ X : Draws (Sampling.Space A) A S, ObjectiveSampling D R X (Sampling.law A) β κ v₀ ∧
      ReducedSampling D R (Sampling.law A) β κ v₀ (observed D X) := by
  obtain ⟨s⟩ := D.reducedTree.support.nonempty_class
  obtain ⟨m,_,hs⟩ := (D.mem_activeLabels _).mp s.property
  obtain ⟨a,_,_⟩ := Finset.mem_image.mp hs
  let : Nonempty A := ⟨a⟩
  let : Nonempty S := ⟨s.val⟩
  obtain ⟨Y,hy⟩ := Sampling.exists_sampling D R β κ v₀
  exact ⟨Y,hy,hy.reducedSampling⟩

omit [IsProbabilityMeasure P] in
theorem observations_only (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ReducedSampling D R P β κ v₀ (observed D X) ∧
    (∀ k, HasStepLaw P (historyInfo (observed D X) k) (observed D X k)
      (fun x => reducedStep D R β (valueAtHistory κ v₀ (past (observed D X) k x)))) ∧
    ∀ i : Incidence D.reducedSupport,
      (∫ r : ℝ, r ∂mixture D R (D.originalMenu i.1.val) i.2.val.val) =
        D.reducedTree.parameters.payoff i :=
  ⟨h.reducedSampling,h.observedStepLaw,mixture_incidence_mean D R hm⟩

theorem retained (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      (∀ k, X.choice k x ∈ D.activeLabels) ∧
      (∀ n, retainedFrequency D κ X n x ∈ intrinsicInterior ℝ (probabilities D.ActiveClass)) ∧
      (∃ B : ℝ, ∀ k, ‖D.restrictValuation (pathValue X κ v₀ k x)‖ ≤ B) ∧
      ∀ s : D.ActiveClass,
        let c := fun j => X.choice j x
        Tendsto (fun k => visitsBefore c k s.val) atTop atTop ∧
        Tendsto (fun k => κ.val s.val / (κ.val s.val + visitsBefore c k s.val)) atTop (𝓝 0) ∧
        Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, choiceIndicator X k s.val x *
          gain κ c k s.val) atTop atTop ∧
        Summable (fun k => (choiceIndicator X k s.val x * gain κ c k s.val)^2) := by
  filter_upwards [h.activeBoundednessAndSampling hm] with x hx
  obtain ⟨hc,hb,_,hvis,hsteps⟩ := hx
  exact ⟨hc,fun n => (interior_iff _).mpr (retainedFrequency_mem_simplex hc n),hb,
    fun s => ⟨hvis s,prior_vanishes_on_visits κ _ _ (hvis s),hsteps s⟩⟩

theorem learning_time (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    let M := retainedMesh D κ
    Tendsto (fun n : ℕ => M.time n / Real.log n) atTop (𝓝 1) ∧
    (∀ T : ℝ, 0 < T → Tendsto (fun t => M.index (t+T) - M.index t) atTop atTop) ∧
    ∀ᵐ x ∂P, let Z := jointInterpolation D X κ v₀ x
      let K := subsequentialLimits (jointObservationState D X κ v₀ x)
      TracksAllWindows (jointFlow D.reducedTree β) Z ∧ realTimeLimits Z = K ∧
      K.Nonempty ∧ IsCompact K ∧ IsConnected K ∧ K ⊆ jointStateDomain D.ActiveClass ∧
      (∀ t ≥ 0, jointFlow D.reducedTree β t '' K = K) ∧
      InternallyChainTransitive (jointFlow D.reducedTree β) K := by
  let := D.reducedSupport.nonempty_class
  refine ⟨exactClock (retainedPrior D κ),fun _ ht => observations (retainedPrior D κ) ht,?_⟩
  filter_upwards [h.continuousTimeApproximation hm] with x hx
  exact hx.2.2.2

end CQL.StandingModel
