module

public import CQL.Prominence.RandomMixedExamples
public import CQL.Prominence.RandomShares

/-! December G.6 and G.8, (G.19) and (G.28)–(G.31). Welfare losses
compare each population with the very same population at no prominence. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
open Uncapped

namespace TwoSetup
variable {M : Market 2}

theorem fine_shares (h : TwoSetup M) (p : Rule 2) :
    fineBrand M p = 1/2 ∧ fineCompetitor M p = (1-(p 1:ℝ))/2 ∧
    fineOutside M p = (p 1:ℝ)/2 := by
  simp only [fineBrand,fineCompetitor,fineOutside,mean,Fin.sum_univ_two,fineSales,sales,
    fine_high_rate M 0 h.high,fine_low_rate M 1 h.low]
  norm_num

theorem fine_payoff (h : TwoSetup M) (p : Rule 2) :
    fineLimitWelfare M p = (M.product 0 + (p 1:ℝ)*M.outside + (1-(p 1:ℝ))*M.competitor)/2 := by
  simp only [fineLimitWelfare,welfare,mean,Fin.sum_univ_two,fineSales,sales,
    fine_high_rate M 0 h.high,fine_low_rate M 1 h.low]
  norm_num
  ring

theorem fine_loss (h : TwoSetup M) :
    fineLimitWelfare M 0 -
      (M.product 0 + twoCut M*M.outside + (1-twoCut M)*M.competitor)/2 =
      twoCut M*(M.competitor-M.outside)/2 := by
  rw [h.fine_payoff]
  norm_num
  ring

theorem welfare_limits (h : TwoSetup M) (p : ℕ → Rule 2)
    (hp : Tendsto (randomProfit M ∘ p) atTop (𝓝 (randomValue M))) :
    Tendsto (capWelfare M ∘ p) atTop (𝓝 (coarseTarget M (twoCut M))) ∧
    Tendsto (limitCompetitor M ∘ p) atTop (𝓝 ((1-twoCut M)/2)) ∧
    0 < (1-twoCut M)/2 ∧ coarseTarget M (twoCut M) < capWelfare M 0 ∧
    Tendsto (fun n => (limitRates M (p n)).valuation) atTop (𝓝 M.outside) := by
  have eq : mean (twoAllocation M) = ((2:ℕ) - (1:ℝ) + twoCut M) / (2:ℕ) := by
    norm_num [twoAllocation_mean]
  simpa only [Nat.cast_ofNat] using coarse_formulas (h.sequence_limits p hp) (twoCut M) eq

theorem mixed_limits (h : TwoSetup M) (s : Fraction) (hs : 0 < (s:ℝ)) (p : ℕ → Rule 2)
    (hp : Tendsto (mixedProfit M s ∘ p) atTop (𝓝 (mixedValue M s))) :
    MixedOutcomes M s p (twoAllocation M) (twoCut M)
      ((M.product 0 + twoCut M*M.outside + (1-twoCut M)*M.competitor)/2)
      ((M.competitor-M.outside)*((s:ℝ)+twoCut M)/2) := by
  have coarse := h.sequence_limits p (coarse_of_mixed M s hs p hp)
  have hz : ruleVector (twoFamily (twoCut M)) = twoAllocation M :=
    twoFamily_eq ⟨h.cut_pos.le,h.cut_mem.2.le⟩
  have z1 : (twoFamily (twoCut M) 1 : ℝ) = twoCut M := congrFun hz 1
  obtain ⟨b,c,o⟩ := h.fine_shares (twoFamily (twoCut M))
  refine aggregate s coarse _ hz _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [twoAllocation_mean]
  · norm_num [b]
  · norm_num [c,z1]
  · norm_num [o,z1]
  · rw [h.fine_payoff,z1]
  · apply sub_pos.mp
    rw [h.fine_loss]
    exact div_pos (mul_pos h.cut_pos (sub_pos.mpr M.outside_lt_competitor)) (by norm_num)
  · change (s:ℝ)*capWelfare M 0 + (1-(s:ℝ))*fineLimitWelfare M 0 - _ = _
    rw [capWelfare_zero,h.fine_payoff]
    norm_num [coarseTarget]
    ring

end TwoSetup

namespace ThreeSetup
variable {M : Market 3}

theorem fine_shares (h : ThreeSetup M) (p : Rule 3) :
    fineBrand M p = (1+(p 1:ℝ))/3 ∧ fineCompetitor M p = (2-(p 1:ℝ)-(p 2:ℝ))/3 ∧
    fineOutside M p = (p 2:ℝ)/3 := by
  simp only [fineBrand,fineCompetitor,fineOutside,mean,Fin.sum_univ_three,fineSales,sales,
    fine_high_rate M 0 h.high,fine_middle_rate M 1 h.medium h.medium_lt,fine_low_rate M 2 h.low]
  norm_num
  ring

theorem fine_payoff (h : ThreeSetup M) (p : Rule 3) :
    fineLimitWelfare M p = (M.product 0 + (p 1:ℝ)*M.product 1 +
      (p 2:ℝ)*M.outside + (2-(p 1:ℝ)-(p 2:ℝ))*M.competitor)/3 := by
  simp only [fineLimitWelfare,welfare,mean,Fin.sum_univ_three,fineSales,sales,
    fine_high_rate M 0 h.high,fine_middle_rate M 1 h.medium h.medium_lt,fine_low_rate M 2 h.low]
  norm_num
  ring

theorem fine_loss (h : ThreeSetup M) :
    fineLimitWelfare M 0 -
      (M.product 0 + M.product 1 + threeCut M*M.outside + (1-threeCut M)*M.competitor)/3 =
      (M.competitor-M.product 1 + threeCut M*(M.competitor-M.outside))/3 := by
  rw [h.fine_payoff]
  norm_num
  ring

theorem welfare_limits (h : ThreeSetup M) (p : ℕ → Rule 3)
    (hp : Tendsto (randomProfit M ∘ p) atTop (𝓝 (randomValue M))) :
    Tendsto (capWelfare M ∘ p) atTop (𝓝 (coarseTarget M (threeCut M))) ∧
    Tendsto (limitCompetitor M ∘ p) atTop (𝓝 ((1-threeCut M)/3)) ∧
    0 < (1-threeCut M)/3 ∧ coarseTarget M (threeCut M) < capWelfare M 0 ∧
    Tendsto (fun n => (limitRates M (p n)).valuation) atTop (𝓝 M.outside) := by
  have eq : mean (threeAllocation M) = ((3:ℕ) - (1:ℝ) + threeCut M) / (3:ℕ) := by
    norm_num [threeAllocation_mean]
  simpa only [Nat.cast_ofNat] using coarse_formulas (h.sequence_limits p hp) (threeCut M) eq

theorem mixed_limits (h : ThreeSetup M) (s : Fraction) (hs : 0 < (s:ℝ)) (p : ℕ → Rule 3)
    (hp : Tendsto (mixedProfit M s ∘ p) atTop (𝓝 (mixedValue M s))) :
    MixedOutcomes M s p (threeAllocation M) (threeCut M)
      ((M.product 0 + M.product 1 + threeCut M*M.outside + (1-threeCut M)*M.competitor)/3)
      (((M.competitor-M.outside)*(2*(s:ℝ)+threeCut M)+(1-(s:ℝ))*(M.competitor-M.product 1))/3) := by
  have coarse := h.sequence_limits p (coarse_of_mixed M s hs p hp)
  have hz : ruleVector (threeFamily (threeCut M)) = threeAllocation M :=
    threeFamily_eq ⟨h.cut_pos.le,h.cut_mem.2.le⟩
  have z1 : (threeFamily (threeCut M) 1 : ℝ) = 1 := congrFun hz 1
  have z2 : (threeFamily (threeCut M) 2 : ℝ) = threeCut M := congrFun hz 2
  obtain ⟨b,c,o⟩ := h.fine_shares (threeFamily (threeCut M))
  refine aggregate s coarse _ hz _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [threeAllocation_mean]
  · norm_num [b,z1]
  · norm_num [c,z1,z2]
  · norm_num [o,z2]
  · rw [h.fine_payoff,z1,z2]
    norm_num
  · apply sub_pos.mp
    rw [h.fine_loss]
    exact div_pos (add_pos (sub_pos.mpr h.medium_lt)
      (mul_pos h.cut_pos (sub_pos.mpr M.outside_lt_competitor))) (by norm_num)
  · change (s:ℝ)*capWelfare M 0 + (1-(s:ℝ))*fineLimitWelfare M 0 - _ = _
    rw [capWelfare_zero,h.fine_payoff]
    norm_num [coarseTarget]
    ring

end ThreeSetup
end CQL.Prominence
