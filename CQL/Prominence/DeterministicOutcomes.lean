module

public import CQL.Prominence.DeterministicRules
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sales and payoffs of the deterministic policies

Appendix G.3–G.4, lines 4579–4724, physical pp. 107–109. States are
ordered high, low for two states and high, medium, low for three.
-/

@[expose] public section
noncomputable section
namespace CQL.Prominence

private theorem profit_zero {J : ℕ} (M : Market J) : profit M 0 = 0 := by
  simp [profit, mean]

structure TwoOutcome (M : Market 2) : Prop where
  rate_mem : twoRate M ∈ Set.Ioo 0 1
  valuation : (limitRates M (deterministicRule {0})).valuation = M.competitor
  sales : limitSales M (deterministicRule {0}) = ![1, twoRate M]
  profit_high : deterministicProfit M {0} = (M.margin 0 + twoRate M * M.margin 1) / 2
  welfare_high : deterministicWelfare M {0} = M.competitor
  welfare_empty : deterministicWelfare M ∅ = M.competitor
  other_sales : ∀ Q, Q ≠ {0} → limitSales M (deterministicRule Q) = 0
  strict : StrictOptimum (deterministicProfit M) {0}

theorem two_outcome {M : Market 2} (h : TwoSetup M) : TwoOutcome M := by
  let H : Finset (Fin 2) := {0}
  have hT : 0 < frequency (deterministicRule H) := by norm_num [H]
  have hT' : frequency (deterministicRule H) < 1 := by norm_num [H]
  have ha : M.competitor < promotedMean M (deterministicRule H) := by
    simpa [H, promotedMean_deterministicRule] using h.high
  have hmix : mixingRate M (deterministicRule H) = twoRate M := by
    rw [mixingRate_eq_sums hT hT']
    norm_num [H, twoRate, Fin.sum_univ_succ]
  have hq : twoRate M ∈ Set.Ioo 0 1 := hmix ▸ mixingRate_mem hT hT' ha
  have hr := limitRates_of_promotedMean_gt hT hT' ha
  rw [hmix] at hr
  have hd : limitSales M (deterministicRule H) = ![1, twoRate M] := by
    funext i
    fin_cases i <;> norm_num [limitSales, hr, sales, H]
  have hp : deterministicProfit M H = (M.margin 0 + twoRate M * M.margin 1) / 2 := by
    rw [deterministicProfit, hd]
    simp [profit, mean, Fin.sum_univ_succ, mul_comm]
  have hb : M.product 1 < M.competitor := h.low.trans M.outside_lt_competitor
  have hcal : twoRate M * (M.competitor - M.product 1) = M.product 0 - M.competitor :=
    div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
  have hw : deterministicWelfare M H = M.competitor := by
    rw [deterministicWelfare, hd]
    norm_num [welfare, mean, limitCompetitor, limitOutside, hr, H, Fin.sum_univ_succ]
    linarith only [hcal]
  have hzero (Q : Finset (Fin 2)) (hQ : Q ≠ H) :
      limitSales M (deterministicRule Q) = 0 := by
    have cases : ∀ P : Finset (Fin 2), P ≠ {0} → P = ∅ ∨ P = {1} ∨ P = Finset.univ := by decide
    rcases cases Q hQ with rfl | rfl | rfl
    · exact limitSales_endpoint (Or.inl (by simp))
    · apply limitSales_of_promotedMean_lt
      simpa [promotedMean_deterministicRule] using h.low
    · exact limitSales_endpoint (Or.inr (by norm_num))
  refine ⟨hq, congrArg Rates.valuation hr, hd, hp, hw, deterministicWelfare_empty M, hzero, ?_⟩
  intro Q hQ
  change deterministicProfit M Q < deterministicProfit M H
  rw [hp, deterministicProfit, hzero Q hQ, profit_zero]
  exact div_pos (add_pos (h.margin_pos 0) (mul_pos hq.1 (h.margin_pos 1))) (by norm_num)

structure ThreeOutcome (M : Market 3) : Prop where
  rate_mem : threeRate M ∈ Set.Ioo 0 1
  valuation_high : (limitRates M (deterministicRule {0})).valuation = M.competitor
  valuation_pair : (limitRates M (deterministicRule {0, 1})).valuation = (M.product 0 + M.product 1)/2
  valuation_medium : (limitRates M (deterministicRule {1})).valuation = M.product 1
  sales_high : limitSales M (deterministicRule {0}) = ![1, threeRate M, threeRate M]
  sales_pair : limitSales M (deterministicRule {0, 1}) = ![1, 1, 0]
  sales_medium : limitSales M (deterministicRule {1}) = ![0, 1, 0]
  other_sales : ∀ Q, Q = ∅ ∨ 2 ∈ Q → limitSales M (deterministicRule Q) = 0
  profit_high : deterministicProfit M {0} = (M.margin 0 + threeRate M * (M.margin 1 + M.margin 2))/3
  profit_pair : deterministicProfit M {0, 1} = (M.margin 0 + M.margin 1)/3
  profit_medium : deterministicProfit M {1} = M.margin 1 / 3
  other_profit : ∀ Q, Q = ∅ ∨ 2 ∈ Q → deterministicProfit M Q = 0
  welfare_high : deterministicWelfare M {0} = M.competitor
  welfare_empty : deterministicWelfare M ∅ = M.competitor
  welfare_pair : deterministicWelfare M {0, 1} = (M.product 0 + M.product 1 + M.competitor)/3
  welfare_pair_le : deterministicWelfare M {0, 1} ≤ M.competitor
  competitor_high : limitCompetitor M (deterministicRule {0}) = 2 * (1-threeRate M)/3
  competitor_pair : limitCompetitor M (deterministicRule {0, 1}) = 1/3

private theorem three_other_sales {M : Market 3} (h : ThreeSetup M) (Q : Finset (Fin 3))
    (hQ : Q = ∅ ∨ 2 ∈ Q) : limitSales M (deterministicRule Q) = 0 := by
  rcases hQ with rfl | hl
  · exact limitSales_endpoint (Or.inl (by simp))
  have cases : ∀ P : Finset (Fin 3), 2 ∈ P →
      P = {2} ∨ P = {0, 2} ∨ P = {1, 2} ∨ P = Finset.univ := by decide
  have hsum := M.mean_lt_outside
  norm_num [mean, Fin.sum_univ_succ] at hsum
  rcases cases Q hl with rfl | rfl | rfl | rfl
  · apply limitSales_of_promotedMean_lt
    simpa [promotedMean_deterministicRule] using h.low
  · apply limitSales_of_promotedMean_lt
    norm_num [promotedMean_deterministicRule]
    linarith [h.medium]
  · apply limitSales_of_promotedMean_lt
    norm_num [promotedMean_deterministicRule]
    linarith [h.high, M.outside_lt_competitor]
  · exact limitSales_endpoint (Or.inr (by norm_num))

theorem three_outcome {M : Market 3} (h : ThreeSetup M) : ThreeOutcome M := by
  let H : Finset (Fin 3) := {0}
  let HM : Finset (Fin 3) := {0, 1}
  let Mid : Finset (Fin 3) := {1}
  have hT : 0 < frequency (deterministicRule H) := by norm_num [H]
  have hT' : frequency (deterministicRule H) < 1 := by norm_num [H]
  have ha : M.competitor < promotedMean M (deterministicRule H) := by
    simpa [H, promotedMean_deterministicRule] using h.high
  have hmix : mixingRate M (deterministicRule H) = threeRate M := by
    rw [mixingRate_eq_sums hT hT']
    norm_num [H, threeRate, Fin.sum_univ_succ]
    ring
  have hq : threeRate M ∈ Set.Ioo 0 1 := hmix ▸ mixingRate_mem hT hT' ha
  have hr := limitRates_of_promotedMean_gt hT hT' ha
  rw [hmix] at hr
  have hpa : promotedMean M (deterministicRule HM) = (M.product 0 + M.product 1)/2 := by
    norm_num [HM, promotedMean_deterministicRule]
  have hpr : limitRates M (deterministicRule HM) = ⟨(M.product 0 + M.product 1)/2, 1, 0⟩ := by
    rw [limitRates_of_promotedMean_le (by norm_num [HM]) (by norm_num [HM]) _ _, hpa]
    · rw [hpa]
      linarith [h.high, h.medium, M.outside_lt_competitor]
    · rw [hpa]
      exact h.pair_le
  have hma : promotedMean M (deterministicRule Mid) = M.product 1 := by
    simp [Mid, promotedMean_deterministicRule]
  have hmr : limitRates M (deterministicRule Mid) = ⟨M.product 1, 1, 0⟩ := by
    rw [limitRates_of_promotedMean_le (by norm_num [Mid]) (by norm_num [Mid]) _ _, hma]
    · rw [hma]
      exact h.medium
    · rw [hma]
      exact h.medium_lt.le
  have hd : limitSales M (deterministicRule H) = ![1, threeRate M, threeRate M] := by
    funext i
    fin_cases i <;> norm_num [limitSales, hr, sales, H]
  have hpd : limitSales M (deterministicRule HM) = ![1, 1, 0] := by
    funext i
    fin_cases i <;> norm_num [limitSales, hpr, sales, HM]
  have hmd : limitSales M (deterministicRule Mid) = ![0, 1, 0] := by
    funext i
    fin_cases i <;> norm_num [limitSales, hmr, sales, Mid]
  have hden : 0 < 2*M.competitor - M.product 1 - M.product 2 := by
    linarith [h.medium_lt, h.low, M.outside_lt_competitor]
  have hcal : threeRate M * (2*M.competitor-M.product 1-M.product 2) = M.product 0-M.competitor :=
    div_mul_cancel₀ _ hden.ne'
  have hw : deterministicWelfare M HM = (M.product 0 + M.product 1 + M.competitor)/3 := by
    rw [deterministicWelfare, hpd]
    norm_num [welfare, mean, limitCompetitor, limitOutside, hpr, HM, Fin.sum_univ_succ]
    ring
  refine ⟨hq, congrArg Rates.valuation hr, congrArg Rates.valuation hpr, congrArg Rates.valuation hmr,
    hd, hpd, hmd, three_other_sales h, ?_, ?_, ?_, ?_, ?_, deterministicWelfare_empty M, hw, ?_, ?_, ?_⟩
  · change deterministicProfit M H = _
    rw [deterministicProfit, hd]
    norm_num [profit, mean, Fin.sum_univ_succ]
    ring
  · change deterministicProfit M HM = _
    rw [deterministicProfit, hpd]
    simp [profit, mean, Fin.sum_univ_succ]
  · change deterministicProfit M Mid = _
    rw [deterministicProfit, hmd]
    simp [profit, mean, Fin.sum_univ_succ]
  · intro Q hQ
    rw [deterministicProfit, three_other_sales h Q hQ, profit_zero]
  · change deterministicWelfare M H = _
    rw [deterministicWelfare, hd]
    norm_num [welfare, mean, limitCompetitor, limitOutside, hr, H, Fin.sum_univ_succ]
    linarith only [hcal]
  · change deterministicWelfare M HM ≤ _
    rw [hw]
    linarith [h.pair_le]
  · change limitCompetitor M (deterministicRule H) = _
    norm_num [limitCompetitor, hr, H]
    ring
  · change limitCompetitor M (deterministicRule HM) = _
    norm_num [limitCompetitor, hpr, HM]

end CQL.Prominence
