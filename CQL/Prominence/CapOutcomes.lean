module

public import CQL.Prominence.CapProgramValues
public import CQL.Prominence.DeterministicRules

/-! Physical surplus and welfare accounting behind G.9–G.10. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

def salesGap (M : Market J) (d : Fin J → ℝ) : ℝ := mean fun i => (M.competitor-M.product i)*d i

@[fun_prop] theorem continuous_salesGap (M : Market J) : Continuous (salesGap M) := by unfold salesGap mean; fun_prop

theorem salesGap_eq (M : Market J) (d : Fin J → ℝ) : salesGap M d = -(surplus M M.competitor d)/(J:ℝ) := by
  unfold salesGap mean surplus
  rw [← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem salesGap_nonnegative (M : Market J) {d : Fin J → ℝ} (hc : surplus M M.competitor d ≤ 0) : 0 ≤ salesGap M d := by
  rw [salesGap_eq]
  exact div_nonneg (neg_nonneg.mpr hc) M.card_pos.le

theorem salesGap_zero_iff (M : Market J) (d : Fin J → ℝ) : salesGap M d = 0 ↔ surplus M M.competitor d = 0 := by
  rw [salesGap_eq]
  simp [M.card_pos.ne']

theorem limit_surplus_value (M : Market J) (p : Rule J) (c : ℝ) :
    surplus M c (limitSales M p) = (J:ℝ) * (((limitRates M p).valuation-c)*mean (limitSales M p)) := by
  let b := equilibriumBranch M p
  have br : IsBranch M p b := equilibriumBranch_isBranch M p
  have sales := br.sales_tendsto
  have eq := tendsto_nhds_unique_of_forall (br.rate_table.1.mul ((continuous_stateMean.tendsto _).comp sales))
    (weighted_mean_tendsto sales M.product) (fun β =>
      (congrArg (· * mean (finiteSales M p β (b β))) (br β)).trans (target_mul_salesMass M p β (b β)))
  have split : (surplus M c (limitSales M p))/(J:ℝ) =
      mean (fun i => M.product i*limitSales M p i) - c*mean (limitSales M p) := by
    change mean (fun i => (M.product i-c)*limitSales M p i) = _
    simp_rw [sub_mul,mul_comm c (limitSales M p _)]
    rw [mean_sub,mean_mul_const,mul_comm]
  apply (div_left_inj₀ M.card_pos.ne').mp
  rw [split,mul_div_cancel_left₀ _ M.card_pos.ne',← eq]
  ring

theorem limitOutside_nonnegative (M : Market J) (p : Rule J) : 0 ≤ limitOutside M p := by
  apply mul_nonneg (frequency_nonneg p) (sub_nonneg.mpr ?_)
  dsimp only [limitRates]
  repeat' split <;> norm_num

theorem capWelfare_formula (M : Market J) (p : Rule J) :
    capWelfare M p = M.competitor-salesGap M (limitSales M p)-(M.competitor-M.outside)*limitOutside M p := by
  have total : mean (limitSales M p) + limitCompetitor M p + limitOutside M p = 1 := by
    rw [limitSales,mean_sales M p]
    unfold limitCompetitor limitOutside
    ring
  have gap : salesGap M (limitSales M p) = M.competitor*mean (limitSales M p) - mean (fun i => M.product i*limitSales M p i) := by
    unfold salesGap
    simp_rw [sub_mul,mul_comm M.competitor (limitSales M p _)]
    rw [mean_sub,mean_mul_const,mul_comm]
  unfold capWelfare welfare
  rw [gap]
  linear_combination M.competitor*total

theorem capWelfare_le (M : Market J) (p : Rule J) : capWelfare M p ≤ M.competitor := by
  have gap := salesGap_nonnegative M (limitSales_feasible_and_frequency M p).1.2.2
  rw [capWelfare_formula]
  linarith only [gap,mul_nonneg (sub_nonneg.mpr M.outside_lt_competitor.le) (limitOutside_nonnegative M p)]

@[simp] theorem capWelfare_zero (M : Market J) : capWelfare M 0 = M.competitor := by
  simp [capWelfare,limitOutside,limitCompetitor,limitRates,welfare,mean]

theorem calibrated_actual_in_competitor (M : Market J) (ρ : Fraction) (p : Rule J) (hp : p ∈ cappedRules ρ)
    (hc : surplus M M.competitor (limitSales M p) = 0) : limitSales M p ∈ cappedCompetitor M ρ := by
  obtain ⟨hd,hfreq⟩ := limitSales_feasible_and_frequency M p
  refine ⟨hd.1,hc,(face_cap_iff M ρ hd).mp ?_⟩
  simpa [minimumFrequency,hc] using hfreq.trans hp

theorem neutral_sales_in_competitor (M : Market J) (ρ : Fraction) (p : Rule J) (hp : p ∈ cappedRules ρ)
    (hw : capWelfare M p = M.competitor) : limitSales M p ∈ cappedCompetitor M ρ := by
  apply calibrated_actual_in_competitor M ρ p hp
  apply (salesGap_zero_iff M _).mp
  have gap := salesGap_nonnegative M (limitSales_feasible_and_frequency M p).1.2.2
  rw [capWelfare_formula] at hw
  linarith only [gap,hw,mul_nonneg (sub_nonneg.mpr M.outside_lt_competitor.le) (limitOutside_nonnegative M p)]

theorem competitor_neutral_implementation (M : Market J) (ρ : Fraction) (d : Fin J → ℝ) (hd : d ∈ cappedCompetitor M ρ) :
    ∃ p ∈ cappedRules ρ, limitSales M p = d ∧ capWelfare M p = M.competitor := by
  obtain ⟨_,p,hp,_,sales,_,_,_,hz,hn⟩ := capped_competitor_recovery M ρ d hd
  refine ⟨p,hp,sales,?_⟩
  by_cases zero : d = 0
  · rw [hz zero,capWelfare_zero]
  obtain ⟨pos,one,atC,overC⟩ := hn zero
  have qnon := le_minSale M d fun i => (hd.1 i).1
  have promo : M.competitor ≤ promotedMean M p := (eq_or_lt_of_le qnon).elim (fun h => (atC h.symm).ge) (fun h => (overC h).le)
  have over := M.outside_lt_competitor.trans_le promo
  have noOutside : limitOutside M p = 0 := by
    unfold limitOutside
    by_cases h : promotedMean M p ≤ M.competitor
    · simp [limitRates_of_promotedMean_le pos one over h]
    · simp [limitRates_of_promotedMean_gt pos one (lt_of_not_ge h)]
  rw [capWelfare_formula,sales,(salesGap_zero_iff M _).mpr hd.2.1,noOutside]
  ring

/-- The neutral exact maximizer criterion includes a tied pair of program values and zero gross margins. -/
theorem neutral_attainment_iff (M : Market J) (ρ : Fraction) :
    (∃ p ∈ cappedRules ρ, capProfit M p = capValue M ρ ∧ capWelfare M p = M.competitor) ↔
    directValue M ρ ≤ competitorValue M ρ := by
  constructor
  · rintro ⟨p,hp,hprofit,hw⟩
    have hb := (competitor_maximum M ρ).2 ⟨_,neutral_sales_in_competitor M ρ p hp hw,rfl⟩
    exact (le_max_left _ _).trans (((cap_value_eq_max M ρ).symm.trans hprofit.symm).le.trans hb)
  · intro order
    obtain ⟨d,hd,he⟩ := (competitor_maximum M ρ).1
    obtain ⟨p,hp,sales,hw⟩ := competitor_neutral_implementation M ρ d hd
    refine ⟨p,hp,?_,hw⟩
    rw [cap_value_eq_max,max_eq_right order,capProfit,sales,he]

end CQL.Prominence
