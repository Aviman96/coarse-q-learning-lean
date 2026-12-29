module

public import CQL.Prominence.RandomGeneral
public import CQL.Prominence.RandomSelection
import Mathlib.Tactic.FinCases

/-! December lines 7521–7523 and 7674–7677, and footnote 37 at line
1522. Ratio ties can give distinct welfare limits. Consumer composition
can change the preferred deterministic policy. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence.Uncapped

def ratioMarket : Market 3 where
  product := ![2,-2,-4]
  margin := ![1,2,4]
  outside := 0
  competitor := 1
  mean_lt_outside := by norm_num [mean,Fin.sum_univ_three]
  outside_lt_competitor := by norm_num
  some_above_outside := ⟨0,by norm_num⟩
  margin_nonneg := by intro i; fin_cases i <;> norm_num

def ratioFirst : Rule 3 := ![1,1,0]
def ratioSecond : Rule 3 := ![1,0,clipFraction (1/2)]

theorem tied_allocations :
    marginRatio ratioMarket 1 = marginRatio ratioMarket 2 ∧
    GreedySales ratioMarket ratioFirst 1 ∧ GreedySales ratioMarket ratioSecond 2 := by
  refine ⟨by norm_num [ratioMarket,marginRatio,shortfall],?_,?_⟩
  all_goals
    constructor
    all_goals
      first
      | intro i; fin_cases i <;>
          norm_num [ratioFirst,ratioSecond,clipFraction,ratioMarket,marginRatio,shortfall]
      | norm_num [ratioFirst,ratioSecond,clipFraction,ratioMarket,surplus,ruleVector,Fin.sum_univ_three]

theorem tied_implementations :
    ratioFirst ≠ ratioSecond ∧
    Tendsto (randomProfit ratioMarket ∘ lowerAt ratioFirst 1) (𝓝[>] (0:ℝ)) (𝓝 (randomValue ratioMarket)) ∧
    Tendsto (randomProfit ratioMarket ∘ lowerAt ratioSecond 2) (𝓝[>] (0:ℝ)) (𝓝 (randomValue ratioMarket)) ∧
    Tendsto (capWelfare ratioMarket ∘ lowerAt ratioFirst 1) (𝓝[>] (0:ℝ)) (𝓝 (1/3)) ∧
    Tendsto (capWelfare ratioMarket ∘ lowerAt ratioSecond 2) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
  obtain ⟨_,h,k⟩ := tied_allocations
  have a := h.recovery.coarse_outcomes.payoff
  have b := k.recovery.coarse_outcomes.payoff
  refine ⟨?_,h.recovery.limits.2,k.recovery.limits.2,?_,?_⟩
  · intro eq
    have e := congrArg (fun p : Rule 3 => (p 1:ℝ)) eq
    norm_num [ratioFirst,ratioSecond] at e
  · norm_num [ratioFirst,ratioMarket,ruleVector,mean,Fin.sum_univ_three] at a ⊢
    exact a
  norm_num [ratioSecond,ratioMarket,clipFraction,ruleVector,mean,Fin.sum_univ_three] at b ⊢
  exact b

def compositionMarket : Market 3 where
  product := ![6,2,-8]
  margin := ![3,1,13]
  outside := 1
  competitor := 4
  mean_lt_outside := by norm_num [mean,Fin.sum_univ_three]
  outside_lt_competitor := by norm_num
  some_above_outside := ⟨0,by norm_num⟩
  margin_nonneg := by intro i; fin_cases i <;> norm_num

theorem composition_switch :
    ThreeSetup compositionMarket ∧
    mixedDet compositionMarket (clipFraction (1/2)) {0} =
      mixedDet compositionMarket (clipFraction (1/2)) {0,1} ∧
    LeastProminenceOptimum (mixedDet compositionMarket (clipFraction (1/2))) {0} ∧
    LeastProminenceOptimum (mixedDet compositionMarket (clipFraction (1/4))) {0,1} := by
  have h : ThreeSetup compositionMarket := by
    constructor
    all_goals first | intro i; fin_cases i <;> norm_num [compositionMarket] | norm_num [compositionMarket]
  refine ⟨h,?_,?_,?_⟩
  · rw [(h.mixed_candidates _).1,(h.mixed_candidates _).2]
    norm_num [compositionMarket,threeRate,clipFraction]
  · apply (h.mixed_selected _ (by norm_num [clipFraction]) _).2
    norm_num [compositionMarket,threeRate,clipFraction]
  apply (h.mixed_selected _ (by norm_num [clipFraction]) _).2
  norm_num [compositionMarket,threeRate,clipFraction]

end CQL.Prominence.Uncapped
