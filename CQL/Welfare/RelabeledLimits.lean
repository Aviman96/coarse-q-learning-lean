module

public import CQL.Probability.RelabeledLearning
public import CQL.Welfare.Accounting
public import CQL.Welfare.StatisticFlow

/-!
# Realized rewards when a relabeled equilibrium attracts harmonic learning

For the December F.12 proof, lines 6852–6864. The argument works with
arbitrary signed observations and finite second moments, using the
retained prior correction from F.2. The outer sensitivity limit comes later.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace CQL.Probability

variable {I A S Ω : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype S] [DecidableEq S] [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws A} {κ : Prior S} {v₀ : Valuation S} {β : Sensitivity} {M₂ : ℝ}

/-- The equilibrium joint state and the actual realized payoff converge
on the same probability-one event for each fixed model and sensitivity. -/
theorem ObjectiveSampling.relabeled_reward_limit (sample : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) {T : ReducedTree I} {e : D.ActiveClass ≃ I}
    (h : TableRelabel D.reducedTree T e) {v : Valuation I} (hv : IsSVE T β v)
    (converges : ConvergesTo D X P β κ v₀ (v ∘ e)) :
    ∀ᵐ x ∂P,
      Tendsto (jointObservationState D X κ v₀ x) atTop
        (𝓝 (v ∘ e, propensity D.reducedTree β (v ∘ e))) ∧
      Tendsto (CQL.realizedWelfare (fun k => reward X k x)) atTop
        (𝓝 (welfare T (logitProfile T.support β v))) := by
  have eq : welfareStatistic (v ∘ e, propensity D.reducedTree β (v ∘ e)) =
      expectedWelfare T β (v, propensity T β v) := by
    have val : (v ∘ e) ∘ e.symm = v := by funext i; simp
    rw [expectedWelfare_eq_sum_propensity_mul_assessment]
    unfold welfareStatistic
    refine Fintype.sum_equiv e _ _ fun i => ?_
    change propensity D.reducedTree β (v ∘ e) i * v (e i) =
      propensity T β v (e i) * assessment T β v (e i)
    rw [← h.propensity_eq β (v ∘ e), val, ← congrFun hv (e i)]
  filter_upwards [converges, sample.welfareAccounting hm] with x hc ha
  have hj : Tendsto (jointObservationState D X κ v₀ x) atTop
      (𝓝 (v ∘ e, propensity D.reducedTree β (v ∘ e))) := hc
  have ht := continuous_welfareStatistic.continuousAt.tendsto.comp hj
  have sum := ha.2.add ht
  rw [zero_add, eq] at sum
  exact ⟨hj, sum.congr fun n => sub_add_cancel _ _⟩

end CQL.Probability
