module

public import CQL.Wine.Welfare
public import CQL.Probability.CompetitiveAllLevels
public import CQL.Probability.StableSelection
public import CQL.Dynamics.ExponentialStability
public import CQL.Welfare.RelabeledLimits

/-!
# Learning and welfare at each fixed sensitivity

December 24, lines 739–749, 1243–1251 and 6634–6646. Work with every
physical realization of the table, with arbitrary finite prior values
and positive counts. The event used for the loss on a low branch
includes convergence to that branch.
-/

@[expose] public section
noncomputable section
namespace CQL.Wine
open Filter MeasureTheory Probability
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- Joint learning, observed average reward and its oracle shortfall on one path. -/
def Outcome (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
    (e : D.ActiveClass ≃ Label) (z : ℝ) (β : Sensitivity) (v : Valuation Label) (x : Ω) : Prop :=
  Tendsto (jointObservationState D X κ v₀ x) atTop
      (𝓝 (v ∘ e, propensity D.reducedTree β (v ∘ e))) ∧
  Tendsto (CQL.realizedWelfare (fun k => reward X k x)) atTop
      (𝓝 (welfare (tree z) (logitProfile support β v))) ∧
  Tendsto (fun n => coarseWelfare (tree z) - CQL.realizedWelfare (fun k => reward X k x) n)
      atTop (𝓝 (equilibriumLoss z β v))

variable {D : ObjectiveModel A S} {X : Draws Ω A S}
  {e : D.ActiveClass ≃ Label} {κ : Prior S} {v₀ : Valuation S}
  {z : ℝ} {β : Sensitivity}

private theorem statistic_eq (rel : TableRelabel D.reducedTree (tree z) e)
    {v : Valuation Label} (hv : IsSVE (tree z) β v) :
    welfareStatistic (v ∘ e, propensity D.reducedTree β (v ∘ e)) =
      welfare (tree z) (logitProfile support β v) := by
  have he : (v ∘ e) ∘ e.symm = v := by funext i; simp
  change _ = expectedWelfare (tree z) β (v, propensity (tree z) β v)
  rw [expectedWelfare_eq_sum_propensity_mul_assessment]
  unfold welfareStatistic
  refine Fintype.sum_equiv e _ _ fun i => ?_
  change propensity D.reducedTree β (v ∘ e) i * v (e i) =
    propensity (tree z) β v (e i) * assessment (tree z) β v (e i)
  rw [← rel.propensity_eq β (v ∘ e), he, ← congrFun hv (e i)]

variable [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P] {M₂ : ℝ}
  (sample : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)

include sample hm

theorem outcome_of_convergence (rel : TableRelabel D.reducedTree (tree z) e) :
    ∀ᵐ x ∂P, ∀ v, IsSVE (tree z) β v →
      Tendsto (jointObservationState D X κ v₀ x) atTop
          (𝓝 (v ∘ e, propensity D.reducedTree β (v ∘ e))) →
      Outcome D X κ v₀ e z β v x := by
  filter_upwards [sample.welfareAccounting hm] with x hx
  intro v hv ht
  have hw : Tendsto (CQL.realizedWelfare (fun k => reward X k x)) atTop
      (𝓝 (welfare (tree z) (logitProfile support β v))) := by
    have hs := hx.2.add (continuous_welfareStatistic.continuousAt.tendsto.comp ht)
    rw [zero_add, statistic_eq rel hv] at hs
    exact hs.congr fun n => sub_add_cancel _ _
  exact ⟨ht,hw,hw.const_sub _⟩

theorem physical_convergence (rel : TableRelabel D.reducedTree (tree z) e) :
    ∀ᵐ x ∂P, ∃ v, IsSVE (tree z) β v ∧ Outcome D X κ v₀ e z β v x := by
  have hc : Fintype.card D.ActiveClass ≤ 2 :=
    (Fintype.card_congr e).trans_le (by decide)
  filter_upwards [sample.competitive_all hm (.of_twoClasses _ hc),
    outcome_of_convergence sample hm rel] with x hx h
  obtain ⟨p,hp,ht⟩ := hx
  have hv := (rel.sve_iff β p).mp hp
  refine ⟨_,hv,h _ hv ?_⟩
  rwa [show (p ∘ e.symm) ∘ e = p by funext i; simp]

theorem positive_outcome (rel : TableRelabel D.reducedTree (tree z) e)
    {v : Valuation Label} (hv : IsSVE (tree z) β v) (hs : Stable z β v) :
    0 < P {x | Outcome D X κ v₀ e z β v x} := by
  have hp : IsSVE D.reducedTree β (v ∘ e) := by
    rw [rel.sve_iff, show (v ∘ e) ∘ e.symm = v by funext i; simp]
    exact hv
  have hl := (rel.joint_exponential β v hs.2).locallyAsymptoticallyStable
  refine (sample.positive_joint_selection hm hp hl).trans_le (measure_mono_ae ?_)
  filter_upwards [outcome_of_convergence sample hm rel] with x hx
  exact hx v hv

theorem low_selection (rel : TableRelabel D.reducedTree (tree 0) e) (h : Large β) :
    0 < P {x | Outcome D X κ v₀ e 0 β (chianti β) x} ∧
    0 < P {x | Outcome D X κ v₀ e 0 β (bordeaux β) x} :=
  ⟨positive_outcome sample hm rel (low_sve h).1 (low_dynamics h).1,
   positive_outcome sample hm rel (low_sve h).2.2 (low_dynamics h).2.2⟩

theorem high_selection (rel : TableRelabel D.reducedTree (tree (11/3)) e) :
    ∀ᵐ x ∂P, Outcome D X κ v₀ e (11/3) β (high β) x := by
  filter_upwards [physical_convergence sample hm rel] with x hx
  obtain ⟨v,hv,ho⟩ := hx
  rwa [(high_iff β v).mp hv] at ho

end CQL.Wine
