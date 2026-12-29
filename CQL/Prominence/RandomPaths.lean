module

public import CQL.Prominence.RandomExamples

/-! December G.6 and Main §4.2 (1398–1452). Entire intervals, including
the initial substitution of promoted for competitive sales in two states.
The policy limits below use real parameters approaching the cutoff from below. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence

namespace TwoSetup
variable {M : Market 2}

theorem promoted_mean (M : Market 2) {t : ℝ} (ht : t ∈ Icc 0 1) :
    promotedMean M (twoFamily t) = (M.product 0 + t*M.product 1)/(1+t) := by
  rw [promotedMean,promotedMass,frequency,mean,mean,div_div_div_cancel_right₀ M.card_pos.ne']
  norm_num [twoFamily,Fin.sum_univ_two,clipFraction_val ht]

theorem initial_substitution (h : TwoSetup M) {t : ℝ} (ht : t ∈ Icc 0 (twoRate M)) :
    limitSales M (twoFamily t) = ![1,twoRate M] ∧
    (limitRates M (twoFamily t)).valuation = M.competitor ∧
    (limitRates M (twoFamily t)).promoted = 1 ∧
    t + (1-t)*(limitRates M (twoFamily t)).competitive = twoRate M := by
  have hu := ht.2.trans_lt (two_outcome h).rate_mem.2
  have box : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,hu.le⟩
  have freq : frequency (twoFamily t) = (1 + t)/2 := by
    norm_num [frequency,mean,Fin.sum_univ_two,twoFamily,clipFraction_val box]
  have pos : 0 < frequency (twoFamily t) := by rw [freq]; linarith [ht.1]
  have one : frequency (twoFamily t) < 1 := by rw [freq]; linarith
  have hc : M.competitor ≤ promotedMean M (twoFamily t) := by
    rw [promoted_mean M box,le_div_iff₀ (by linarith [ht.1] : 0 < 1+t)]
    linarith only [h.q_balance,mul_le_mul_of_nonneg_right ht.2
      (sub_nonneg.mpr (h.low.trans M.outside_lt_competitor).le)]
  have rates : (limitRates M (twoFamily t)).valuation = M.competitor ∧
      (limitRates M (twoFamily t)).promoted = 1 := by
    rcases hc.eq_or_lt with he|hl
    · rw [limitRates_of_promotedMean_le pos one (M.outside_lt_competitor.trans_le hc) he.ge,← he]
      exact ⟨rfl,rfl⟩
    rw [limitRates_of_promotedMean_gt pos one hl]
    exact ⟨rfl,rfl⟩
  have high : limitSales M (twoFamily t) 0 = 1 := by
    rw [limitSales,rates.2]
    simp [sales,twoFamily]
  have zero := limit_surplus_value M (twoFamily t) M.competitor
  rw [rates.1,sub_self,zero_mul,mul_zero,surplus,Fin.sum_univ_two,high] at zero
  have low : limitSales M (twoFamily t) 1 = twoRate M := by
    apply (eq_div_iff (sub_pos.mpr (h.low.trans M.outside_lt_competitor)).ne').2
    linarith only [zero]
  refine ⟨?_,rates.1,rates.2,?_⟩
  · funext i
    fin_cases i
    · exact high
    exact low
  rw [limitSales,rates.2] at low
  simpa [sales,twoFamily,clipFraction_val box] using low

theorem direct_interval (h : TwoSetup M) {t : ℝ} (ht : t ∈ Ioo (twoRate M) (twoCut M)) :
    promotedOnly M (twoFamily t) ∧ limitSales M (twoFamily t) = ![1,t] ∧
    randomProfit M (twoFamily t) = (M.margin 0 + t*M.margin 1)/2 ∧
    (limitRates M (twoFamily t)).valuation = (M.product 0 + t*M.product 1)/(1+t) := by
  have box : t ∈ Icc (0:ℝ) 1 := ⟨((two_outcome h).rate_mem.1.trans ht.1).le,
    (ht.2.trans h.cut_mem.2).le⟩
  have dir : promotedOnly M (twoFamily t) := by
    apply promotedOnly_of_surplus
    · rw [twoFamily_eq box]
      norm_num [surplus,Fin.sum_univ_two]
      linarith only [h.cut_balance,mul_lt_mul_of_pos_right ht.2 (sub_pos.mpr h.low)]
    rw [twoFamily_eq box]
    norm_num [surplus,Fin.sum_univ_two]
    linarith only [h.q_balance,mul_lt_mul_of_pos_right ht.1
      (sub_pos.mpr (h.low.trans M.outside_lt_competitor))]
  have sales := dir.sales_eq.trans (twoFamily_eq box)
  refine ⟨dir,sales,?_,by rw [dir.rates]; exact promoted_mean M box⟩
  rw [randomProfit,sales]
  norm_num [profit,mean,Fin.sum_univ_two,mul_comm]

theorem comparative_statics (h : TwoSetup M) {t u : ℝ}
    (ht : t ∈ Ioo (twoRate M) (twoCut M)) (hu : u ∈ Ioo (twoRate M) (twoCut M)) (lt : t < u) :
    limitSales M (twoFamily t) 1 < limitSales M (twoFamily u) 1 ∧
    randomProfit M (twoFamily t) < randomProfit M (twoFamily u) ∧
    (limitRates M (twoFamily u)).valuation < (limitRates M (twoFamily t)).valuation := by
  obtain ⟨_,xt,pt,vt⟩ := h.direct_interval ht
  obtain ⟨_,xu,pu,vu⟩ := h.direct_interval hu
  rw [xt,xu,pt,pu,vt,vu]
  have tp := (two_outcome h).rate_mem.1.trans ht.1
  refine ⟨lt,by linarith only [mul_lt_mul_of_pos_right lt (h.margin_pos 1)],?_⟩
  apply (div_lt_div_iff₀ (by linarith : 0 < 1+u) (by linarith : 0 < 1+t)).2
  have hh := h.low.trans (M.outside_lt_competitor.trans h.high)
  linarith only [mul_pos (sub_pos.mpr lt) (sub_pos.mpr hh)]

theorem approach (h : TwoSetup M) :
    Tendsto (randomProfit M ∘ twoFamily) (𝓝[<] (twoCut M)) (𝓝 (randomValue M)) ∧
    CoarseConvergence M twoFamily (𝓝[<] (twoCut M)) (twoAllocation M) := by
  have hc : Continuous (fun t : ℝ => ![(1:ℝ),t]) := by fun_prop
  have sales : Tendsto (limitSales M ∘ twoFamily) (𝓝[<] (twoCut M)) (𝓝 (twoAllocation M)) := by
    apply ((hc.tendsto (twoCut M)).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsLT h.cut_mem.1] with t ht
    exact (h.direct_interval ht).2.1.symm
  exact ⟨h.allocation.optimal ▸ ((continuous_profit M).tendsto _).comp sales,
    binding_outcomes M h.allocation.feasible.1 h.binding 0 rfl sales⟩

end TwoSetup

namespace ThreeSetup
variable {M : Market 3}

theorem direct_interval (h : ThreeSetup M) {t : ℝ} (ht : t ∈ Ioo 0 (threeCut M)) :
    promotedOnly M (threeFamily t) ∧ limitSales M (threeFamily t) = ![1,1,t] ∧
    randomProfit M (threeFamily t) = (M.margin 0 + M.margin 1 + t*M.margin 2)/3 := by
  have box : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,(ht.2.trans h.cut_mem.2).le⟩
  have dir : promotedOnly M (threeFamily t) := by
    apply promotedOnly_of_surplus
    · rw [threeFamily_eq box]
      norm_num [surplus,Fin.sum_univ_three]
      linarith only [h.cut_balance,mul_lt_mul_of_pos_right ht.2 (sub_pos.mpr h.low)]
    rw [threeFamily_eq box]
    norm_num [surplus,Fin.sum_univ_three]
    linarith only [h.pair_le,mul_pos ht.1 (sub_pos.mpr (h.low.trans M.outside_lt_competitor))]
  have sales := dir.sales_eq.trans (threeFamily_eq box)
  refine ⟨dir,sales,?_⟩
  rw [randomProfit,sales]
  norm_num [profit,mean,Fin.sum_univ_three,mul_comm]

theorem approach (h : ThreeSetup M) :
    Tendsto (randomProfit M ∘ threeFamily) (𝓝[<] (threeCut M)) (𝓝 (randomValue M)) ∧
    CoarseConvergence M threeFamily (𝓝[<] (threeCut M)) (threeAllocation M) := by
  have hc : Continuous (fun t : ℝ => ![(1:ℝ),1,t]) := by fun_prop
  have sales : Tendsto (limitSales M ∘ threeFamily) (𝓝[<] (threeCut M)) (𝓝 (threeAllocation M)) := by
    apply ((hc.tendsto (threeCut M)).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [Ioo_mem_nhdsLT h.cut_pos] with t ht
    exact (h.direct_interval ht).2.1.symm
  exact ⟨h.allocation.optimal ▸ ((continuous_profit M).tendsto _).comp sales,
    binding_outcomes M h.allocation.feasible.1 h.binding 0 rfl sales⟩

end ThreeSetup
end CQL.Prominence
