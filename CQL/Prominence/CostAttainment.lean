module

public import CQL.Prominence.CostValue

/-! G.15 positive attainment and frequency selection at all nonnegative costs,
including the exact outside-option purchase tie. Appendix pp. 126–127. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

/-- Competitive mixing clears the competitor-surplus equality in the actual sales. -/
theorem mixed_sales_competitor_surplus (M : Market J) (τ : Rule J) (ht : 0 < frequency τ)
    (hu : frequency τ < 1) (ha : M.competitor < promotedMean M τ) :
    surplus M M.competitor (limitSales M τ) = 0 := by
  let q := mixingRate M τ
  let H := surplusMoment M M.competitor (ruleVector τ)
  have ho := M.outside_lt_competitor.trans ha
  have he : limitSales M τ = fun i => q+(1-q)*(ruleVector τ i) := by
    funext i
    simp only [limitSales,limitRates,ht.ne',hu.ne,or_self,ite_false,ho.not_gt,ho.ne',ha.not_ge,sales,ruleVector,q]
    ring
  have hH : 0 < H := by rw [show H = _ from surplusMoment_eq_frequency M _ τ ht]; exact mul_pos ht (sub_pos.mpr ha)
  have hden := add_pos (sub_pos.mpr (M.mean_lt_outside.trans M.outside_lt_competitor)) hH
  have hbal : q * (M.competitor - mean M.product + H) = H := (eq_div_iff hden.ne').mp (mixingRate_eq_surplus M τ ht hu)
  rw [he,surplus_add_const,surplus_one,surplus_rule]
  change q*(J * (mean M.product - M.competitor))+(1-q)*(J*H) = 0
  linear_combination -(J:ℝ)*hbal

/-- Every policy attaining a positive value has strictly positive outside
surplus, and its own sales maximize the allocation program. -/
theorem optimal_rule_positive_surplus (M : Market J) {c : ℝ} (hc : 0 ≤ c) {τ : Rule J}
    (hv : 0 < costValue M c) (hτ : netProfit M c τ = costValue M c) :
    0 < surplus M M.outside (limitSales M τ) ∧ allocationNet M c (limitSales M τ) = costValue M c := by
  have hd := (limitSales_feasible_and_frequency M τ).1
  have hnet := hτ.symm ▸ hv
  have hcost := mul_nonneg hc (frequency_nonneg τ)
  have hg : 0 < profit M (limitSales M τ) := by unfold netProfit at hnet; linarith
  have hn : limitSales M τ ≠ 0 := by intro h; simp [h,profit,mean] at hg
  refine ⟨?_,le_antisymm (allocationNet_le_costValue M hc hd) (hτ ▸ netProfit_le_allocationNet M hc τ)⟩
  have hend : ¬ (frequency τ = 0 ∨ frequency τ = 1) := by
    intro he
    exact hn (funext fun i => by simp [limitSales,limitRates,he,sales])
  have ht := lt_of_le_of_ne (frequency_nonneg τ) (fun he => hend (.inl he.symm))
  have hu := lt_of_le_of_ne (frequency_le_one M τ) (fun he => hend (.inr he))
  have ha : ¬ promotedMean M τ < M.outside := by
    intro he
    exact hn (funext fun i => by simp [limitSales,limitRates,hend,he,sales])
  have sur (b : ℝ) : surplus M b (ruleVector τ) = J * (frequency τ * (promotedMean M τ-b)) := by
    rw [surplus_rule,surplusMoment_eq_frequency M b τ ht]
  by_cases ho : promotedMean M τ = M.outside
  · have hs : limitSales M τ = fun i => (τ i:ℝ)/2 := by funext i; simp [limitSales,limitRates,hend,ho,sales,div_eq_mul_inv]
    have hor : surplus M M.outside (ruleVector τ) = 0 := by rw [sur,ho]; ring
    have hcr : surplus M M.competitor (ruleVector τ) < 0 := by
      rw [sur,ho]; exact mul_neg_of_pos_of_neg M.card_pos (mul_neg_of_pos_of_neg ht (sub_neg.mpr M.outside_lt_competitor))
    have hr : ruleVector τ ∈ feasibleSales M := ⟨fun i => (τ i).2,hor.ge,hcr.le⟩
    have hb := allocationNet_le_costValue M hc hr
    have hhalf : profit M (limitSales M τ) = profit M (ruleVector τ) / 2 := by
      rw [hs,div_eq_mul_inv,profit,profit,← mean_mul_const]
      congr 1
      funext i
      unfold ruleVector
      ring
    simp only [allocationNet,minimumFrequency,ite_eq_left hcr] at hb
    change profit M (ruleVector τ) - c * frequency τ ≤ _ at hb
    unfold netProfit at hτ
    linarith
  · have hp := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm ho)
    by_cases hC : promotedMean M τ ≤ M.competitor
    · have hsales : limitSales M τ = ruleVector τ := by funext i; simp [limitSales,limitRates,hend,ha,ho,hC,sales,ruleVector]
      rw [hsales,sur]
      exact mul_pos M.card_pos (mul_pos ht (sub_pos.mpr hp))
    · rw [outside_surplus_eq,mixed_sales_competitor_surplus M τ ht hu (lt_of_not_ge hC),zero_add]
      exact mul_pos (sub_pos.mpr M.outside_lt_competitor) (sale_sum_pos (fun i => (hd.1 i).1) hn)

theorem positive_costValue_attained_iff (M : Market J) {c : ℝ} (hc : 0 ≤ c) (hv : 0 < costValue M c) :
    (∃ τ, netProfit M c τ = costValue M c) ↔
      ∃ d ∈ feasibleSales M, allocationNet M c d = costValue M c ∧ 0 < surplus M M.outside d := by
  constructor
  · rintro ⟨τ,hτ⟩
    obtain ⟨ho,ha⟩ := optimal_rule_positive_surplus M hc hv hτ
    exact ⟨limitSales M τ,(limitSales_feasible_and_frequency M τ).1,ha,ho⟩
  · rintro ⟨d,hd,ha,ho⟩
    obtain ⟨τ,_,_,_,hz⟩ := optimal_allocation_implementation M c hd ho ha
    exact ⟨τ,hz⟩

end CQL.Prominence
