module

public import CQL.Welfare.PeriodicOrbit
public import CQL.Welfare.History
public import CQL.Welfare.Clock

/-!
# Realized welfare and the length of a cycle

24 December manuscript, Appendix F.2 (physical pp. 107–108, lines 6167–6266).
The probability-one quantifier precedes all choices of orbit and period.
The clock uses the retained prior of the very same physical process.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology

namespace CQL.Probability
open CQL (realizedWelfare)

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]

/-- The clock expansion and both versions of the last-turn calendar share on
the actual retained time mesh, for any fixed positive duration. -/
theorem retainedMesh_recent_share (D : ObjectiveModel A S) (κ : Prior S)
    {τ : ℝ} (hτ : 0 < τ) :
    let a := (retainedMesh D κ).time
    Tendsto (fun n : ℕ => a n - a ⌊(n : ℝ) * Real.exp (-τ)⌋₊) atTop (𝓝 τ) ∧
    Tendsto (fun n : ℕ => (((Finset.range n).filter
      (fun k => a n - a k ≤ τ)).card : ℝ) / n) atTop (𝓝 (1 - Real.exp (-τ))) ∧
    Tendsto (fun n : ℕ => (((Finset.range n).filter
      (fun k => a n - a k < τ)).card : ℝ) / n) atTop (𝓝 (1 - Real.exp (-τ))) := by
  let := D.reducedSupport.nonempty_class
  exact ⟨tendsto_learningClock_sub_floor (retainedPrior D κ) hτ,
    tendsto_learningClock_share_le (retainedPrior D κ) hτ,
    tendsto_learningClock_share_lt (retainedPrior D κ) hτ⟩

variable [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- Appendix F.2. The joint cluster set and the welfare averages come from
one and the same sequence of physical choices and realized rewards. -/
theorem ObjectiveSampling.realized_welfare_and_cycle
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let L := subsequentialLimits (jointObservationState D X κ v₀ x)
      let u := realizedWelfare (fun k => reward X k x)
      let T := D.reducedTree
      (subsequentialLimits u = welfareStatistic '' L ∧
        welfareStatistic '' L = Icc (liminf u atTop) (limsup u atTop) ∧
        IsLeast (welfareStatistic '' L) (liminf u atTop) ∧
        ((∃ c, welfareStatistic '' L = {c}) ↔ ∃ c, ∀ p ∈ L, expectedWelfare T β p = c)) ∧
      (IsGreatest (welfareStatistic '' L) (limsup u atTop) ∧ limsup u atTop ≤ coarseWelfare T ∧
        (limsup u atTop = coarseWelfare T ↔ ∀ r r' : ClassRanking D.ActiveClass,
          rankingWelfare T r = rankingWelfare T r')) ∧
      (∀ τ : ℝ, 0 < τ → ∀ γ : ℝ → Valuation D.ActiveClass × Valuation D.ActiveClass,
        IsJointTrajectoryOn T β γ univ → Function.Periodic γ τ → L = range γ →
        ∀ w ∈ subsequentialLimits u,
          let avg := τ⁻¹ * ∫ s in (0 : ℝ)..τ, expectedWelfare T β (γ s)
          τ / (Real.exp τ - 1) * (coarseWelfare T - avg) ≤ coarseWelfare T - w ∧
          coarseWelfare T - w ≤ τ / (1 - Real.exp (-τ)) * (coarseWelfare T - avg)) := by
  filter_upwards [h.welfareAccumulation hm] with x hx
  have hw := hx.withoutConvergence
  exact ⟨⟨hx.projection, hx.interval, hx.minimum, exists_congr hw.singleton⟩,
    ⟨hx.maximum, hw.upper, hw.equality⟩,
    fun _ hτ _ hγ hper hL _ hmem => hx.periodic_bounds hτ hγ hper hL hmem⟩

/-- F.2, proof of (F.4), specialized to the realized limit set. In particular
the backward history is obtained for each point of L on a common event. -/
theorem ObjectiveSampling.realized_welfare_history
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let L := subsequentialLimits (jointObservationState D X κ v₀ x)
      ∀ p ∈ L, ∃ γ : ℝ → Valuation D.ActiveClass × Valuation D.ActiveClass,
        γ 0 = p ∧ (∀ t, γ t ∈ L) ∧ IsJointTrajectoryOn D.reducedTree β γ univ ∧
        ∀ t, IntegrableOn (fun u =>
          Real.exp (-u) * expectedWelfare D.reducedTree β (γ (t-u))) (Ioi 0) ∧
          welfareStatistic (γ t) =
            ∫ u in Ioi (0 : ℝ), Real.exp (-u) * expectedWelfare D.reducedTree β (γ (t-u)) := by
  filter_upwards [h.welfareAccumulation hm] with x hx
  exact fun _ hp => exists_complete_welfare_history hx.compact hx.subset_domain hx.invariant hp

end CQL.Probability
