module

public import CQL.ThreeArguments.Selection

/-! # The stochastic equivalence at the end of the proof of E.4 -/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter ThreeClass Avoidance MeasureTheory ProbabilityTheory Probability
open scoped Topology

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
    [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
    [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)

include h hm

theorem no_limit (hs : Fintype.card D.ActiveClass = 3) (hh : Hyperbolic D.reducedTree β) :
    (∀ᵐ x ∂P, ¬ ∃ v, Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)) ↔
      Test D.reducedTree β := by
  rw [no_limit_iff h hm hh,← (absence D.reducedTree β hs hh).2]
  exact ⟨fun h ⟨v,hv,hh⟩ => h v hv hh, fun h v hv hh => h ⟨v,hv,hh⟩⟩

theorem no_limit_witness (hs : Fintype.card D.ActiveClass = 3) (hh : Hyperbolic D.reducedTree β)
    (hn : ∀ᵐ x ∂P, ¬ ∃ v, Tendsto (fun n => retainedValue D X κ v₀ n x) atTop (𝓝 v)) :
    let T := D.reducedTree
    ∃ v, IsSVE T β v ∧ 0 < d T β v ∧ 0 < statistic T β v ∧
      Expanding T β v 2 ∧ ∀ a, ∀ y ∈ relativeSpectrum T β v a, 0 < y.re :=
  expanding_witness D.reducedTree β hs hh (Or.inr
    ((absence D.reducedTree β hs hh).2.mpr ((no_limit h hm hs hh).mp hn)))

end CQL.ThreeArguments
