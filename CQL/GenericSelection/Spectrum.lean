module

public import CQL.ThreeArguments.Application
import Mathlib.Tactic.Linarith

/-! # The pair and its restoring terms, including exceptional levels -/

@[expose] public section
noncomputable section
namespace CQL.GenericSelection
open Set Filter MeasureTheory
open scoped Topology
open ThreeClass ThreeArguments

variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

theorem roots (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (hs : Fintype.card S = 3) (a : S) :
    ∃ z w : ℂ, relativeSpectrum T β v a = {z,w} ∧
      z + w = statistic T β v ∧ z * w = d T β v := by
  obtain ⟨z,w,h⟩ := two hs a (assessmentMap T β v)
  have he : complexCharacteristicRoots (assessmentMap T β v - 1) = {z,w} + {-1} :=
    (ThreeClass.split T β v a).trans (congrArg (· + {-1}) h)
  refine ⟨z,w,h,?_,pair_prod he⟩
  rw [← trace_formula T β v hs]
  exact pair_trace he

def feedback (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : ℝ :=
  (β:ℝ) * ∑ s, ∑ r ∈ Finset.univ.erase s, payoffCrowdingCovariance T β v s r

theorem restoring (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (hs : Fintype.card S = 3) (a : S) :
    LinearMap.trace ℝ (Valuation (Other a)) (relative a (assessmentMap T β v)) =
      -2 + feedback T β v ∧
    LinearMap.trace ℝ (Valuation S) (assessmentMap T β v) = feedback T β v ∧
    (0 < statistic T β v ↔ 2 < feedback T β v) := by
  refine ⟨quotient_trace T β v hs a,?_,?_⟩
  · rw [trace_assessment T β v hs]
    change -2 + feedback T β v + 2 = _
    linarith
  · change 0 < -2 + feedback T β v ↔ _
    constructor <;> intro h <;> linarith

theorem equilibrium_bound (hv : IsSVE T β v)
    (hc : ∀ u ∈ payoffBox T, ∀ s r, s ≠ r → payoffCrowdingCovariance T β u s r ≤ 0) :
    statistic T β v ≤ -2 := by
  have he := assessment_mem_payoffBox T β v
  have ha : v ∈ payoffBox T := by rw [show v = assessment T β v from hv]; exact he
  exact nonpositive_covariances T β v (hc v ha)

theorem at_zero (T : ReducedTree S) (v : Valuation S) :
    statistic T 0 v = -2 := by simp [statistic]

end CQL.GenericSelection
