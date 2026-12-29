module

public import CQL.Welfare.Accumulation
public import CQL.Welfare.OracleEquality

/-!
# Welfare without convergence

24 December manuscript, Proposition 5, lines 1149–1164 (physical p. 29)
and Appendix F.2(i)–(ii), lines 6178–6187 (physical pp. 107–108).
This argument uses two-sided derivatives at the extrema of H. It requires
neither point convergence nor periodicity of the limiting dynamics.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology

namespace CQL
open CQL (realizedWelfare)

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {z : ℕ → Valuation S × Valuation S} {u : ℕ → ℝ}

/-- The interval and both attained endpoints, with the convergence criterion
and the exact equality case for the upper bound. The set L is the physical
joint cluster set, and u is the sequence of realized averages. -/
structure WelfareWithoutConvergence (T : ReducedTree S) (β : Sensitivity)
    (L : Set (Valuation S × Valuation S)) (u : ℕ → ℝ) : Prop where
  projection : subsequentialLimits u = welfareStatistic '' L
  interval : subsequentialLimits u = Icc (liminf u atTop) (limsup u atTop)
  minimum : IsLeast (welfareStatistic '' L) (liminf u atTop)
  maximum : IsGreatest (welfareStatistic '' L) (limsup u atTop)
  singleton : ∀ c, welfareStatistic '' L = {c} ↔ ∀ p ∈ L, expectedWelfare T β p = c
  converges : ∀ c, Tendsto u atTop (𝓝 c) ↔ ∀ p ∈ L, expectedWelfare T β p = c
  upper : limsup u atTop ≤ coarseWelfare T
  equality : limsup u atTop = coarseWelfare T ↔
    ∀ r r' : ClassRanking S, rankingWelfare T r = rankingWelfare T r'

/-- F.2(i)–(ii) hold on the same event that yields the joint limit and
the negligible prior correction. No uniformity over parameters is assumed. -/
theorem WelfareAccumulation.withoutConvergence (h : WelfareAccumulation T β z u) :
    WelfareWithoutConvergence T β (subsequentialLimits z) u := by
  obtain ⟨le, eq⟩ := welfareStatistic_max_oracle h.subset_domain h.invariant h.maximum
  refine ⟨h.projection, h.projection.trans h.interval, h.minimum, h.maximum, ?_, ?_, le, eq⟩
  · exact welfareStatistic_image_eq_singleton_iff h.subset_domain h.invariant h.minimum h.maximum
  · exact fun c => (h.convergence c).trans
      (welfareStatistic_const_iff h.subset_domain h.invariant h.minimum h.maximum c)

namespace Probability

variable {A Ω : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A]
  [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- Main Proposition 5 for harmonic learning with the actual retained
valuations and positive counts, including β = 0 and unbounded reward laws
satisfying the maintained second moment condition. -/
theorem ObjectiveSampling.welfareWithoutConvergence (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let L := subsequentialLimits (jointObservationState D X κ v₀ x)
      let w := realizedWelfare (fun k => reward X k x)
      WelfareWithoutConvergence D.reducedTree β L w := by
  filter_upwards [h.welfareAccumulation hm] with x hx
  exact hx.withoutConvergence

/-- Literal interval and convergence formulation of the main text. The same
path determines both extrema and the test for equality in the limsup bound. -/
theorem ObjectiveSampling.welfare_main (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let L := subsequentialLimits (jointObservationState D X κ v₀ x)
      let w := realizedWelfare (fun k => reward X k x)
      (∃ a b, IsLeast (welfareStatistic '' L) a ∧ IsGreatest (welfareStatistic '' L) b ∧
        subsequentialLimits w = Icc a b) ∧
      ((∃ c, Tendsto w atTop (𝓝 c)) ↔ ∃ c, ∀ p ∈ L, expectedWelfare D.reducedTree β p = c) ∧
      limsup w atTop ≤ coarseWelfare D.reducedTree ∧
      (limsup w atTop = coarseWelfare D.reducedTree ↔
        ∀ r r' : ClassRanking D.ActiveClass,
          rankingWelfare D.reducedTree r = rankingWelfare D.reducedTree r') := by
  filter_upwards [h.welfareWithoutConvergence hm] with x hx
  exact ⟨⟨_, _, hx.minimum, hx.maximum, hx.interval⟩, exists_congr hx.converges,
    hx.upper, hx.equality⟩

end Probability
end CQL
