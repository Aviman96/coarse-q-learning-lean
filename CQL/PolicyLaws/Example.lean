module

public import CQL.Prominence.PolicyReduction
public import CQL.Prominence.CapExampleWelfare
public import CQL.Prominence.StateMass
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# A strict sparse improvement preserving both coarse moments

The market, two rules and arithmetic adapt the retained November client
`Audit/M09/g11-final-review/SupportClients.lean`, lines 72–119,
commit d09f569ea7e372968e07f78f0f5478d59db8aab4. The new path comparison
will identify the brand statistic using the actual first physical draw.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Prominence.PolicyLaw

def market : Market 3 where
  product := ![3,1,-7]
  margin := ![1,2,7]
  outside := 0
  competitor := 2
  mean_lt_outside := by norm_num [mean, Fin.sum_univ_three]
  outside_lt_competitor := by norm_num
  some_above_outside := ⟨0, by norm_num⟩
  margin_nonneg i := by fin_cases i <;> norm_num

def initial : Rule 3 := ![⟨9/10, by norm_num⟩, ⟨1/5, by norm_num⟩, ⟨1/20, by norm_num⟩]
def sparse : Rule 3 := ![1, ⟨3/40, by norm_num⟩, ⟨3/40, by norm_num⟩]

/- The state- and menu-weighted distribution of brand observations at β=0
with deterministic product rewards. A nonbrand observation gives the
brand reward statistic the value zero. -/
def brandProbability (p : Rule 3) (i : Fin 3) : ℝ :=
  promotedStateMass p i * promotedRate market 0 0 +
    competitiveStateMass p i * competitiveRate market 0 0

def moment (p : Rule 3) (n : ℕ) : ℝ := ∑ i, brandProbability p i * market.product i ^ n
def variance (p : Rule 3) : ℝ := moment p 2 - (moment p 1)^2

theorem distinct_observation_moments :
    frequency initial = frequency sparse ∧ promotedMass market initial = promotedMass market sparse ∧
      moment sparse 1 = moment initial 1 ∧ variance sparse - variance initial = 1/9 ∧
      brandProbability sparse 0 - brandProbability initial 0 = 1/180 := by
  norm_num [variance, moment, brandProbability, promotedRate, competitiveRate, fullDenom, expValue,
    frequency, promotedMass, promotedStateMass, competitiveStateMass, market, initial, sparse,
    mean, Fin.sum_univ_three]

theorem changed_welfare_with_greater_profit (v : BranchFamily 3) :
    fractionalCount sparse ≤ 2 ∧
    populationProfit market v (11/12) none sparse - populationProfit market v (11/12) none initial =
      13/26640 ∧
    fineLimitWelfare market sparse - fineLimitWelfare market initial = 1/40 ∧
    populationLimitWelfare market sparse (11/12) - populationLimitWelfare market initial (11/12) = 1/480 := by
  refine ⟨?_, ?_⟩
  · change (fractionalCoordinates (ruleVector sparse)).card ≤ 2
    have hs : fractionalCoordinates (ruleVector sparse) ⊆ ({1,2} : Finset (Fin 3)) := by
      intro i hi
      have h := (Finset.mem_filter.mp hi).2
      fin_cases i <;> norm_num [sparse, ruleVector] at *
    exact (Finset.card_le_card hs).trans (by decide)
  · norm_num [populationProfit, populationLimitWelfare, fineLimitWelfare,
      coarseRates, fineSales, fineRates, fineLimitRate, profit, Prominence.welfare,
      limitSales, limitCompetitor, limitOutside, limitRates, mixingRate, sales, promotedMean,
      competitiveMean, promotedMass, frequency, mean, market, initial, sparse, Fin.sum_univ_three]

theorem preserved : Preserved market (equilibriumBranch market) initial sparse :=
  preserved_of_moments (equilibriumBranch_isBranch market)
    distinct_observation_moments.1.symm distinct_observation_moments.2.1.symm

end CQL.Prominence.PolicyLaw
