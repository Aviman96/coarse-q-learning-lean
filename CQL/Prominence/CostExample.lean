module

public import CQL.Prominence.CostSparse
import Mathlib.Tactic.FinCases

/-! G.16, Appendix pp. 127–129. The two-state stationary-rule problem and its
exact sales polytope, fixed-rule purchase law, and consumer accounting. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence.CostExample

def market : Market 2 where
  product := ![4,0]
  margin := fun _ => 1
  outside := 5/2
  competitor := 3
  mean_lt_outside := by norm_num [mean,Fin.sum_univ_two]
  outside_lt_competitor := by norm_num
  some_above_outside := ⟨0,by norm_num⟩
  margin_nonneg := fun _ => zero_le_one

def highOnly : Rule 2 := ![1,0]

def lowRule (t : Fraction) : Rule 2 := ![1,t]

/-- A real-indexed family for the left-hand limits. On [0,1] its second
coordinate equals the given t. -/
def lowFamily (t : ℝ) : Rule 2 := lowRule ⟨min 1 (max 0 t),le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

def realizedWelfare (τ : Rule 2) : ℝ :=
  welfare market (limitSales market τ) (limitCompetitor market τ) (limitOutside market τ)

theorem lowFamily_of_mem {t : ℝ} (ht : t ∈ Icc 0 1) : lowFamily t = lowRule ⟨t,ht⟩ := by
  simp [lowFamily,max_eq_right ht.1,min_eq_right ht.2]

theorem profit_eq (d : Fin 2 → ℝ) : profit market d = (d 0 + d 1)/2 := by
  norm_num [profit,mean,market,Fin.sum_univ_two]

theorem frequency_eq (τ : Rule 2) : frequency τ = ((τ 0:ℝ)+(τ 1:ℝ))/2 := by
  norm_num [frequency,mean,Fin.sum_univ_two]

theorem outside_surplus (d : Fin 2 → ℝ) : surplus market market.outside d = (3*d 0-5*d 1)/2 := by
  norm_num [surplus,market,Fin.sum_univ_two]
  ring

theorem competitor_surplus (d : Fin 2 → ℝ) : surplus market market.competitor d = d 0-3*d 1 := by
  norm_num [surplus,market,Fin.sum_univ_two]; ring

theorem feasible_iff (d : Fin 2 → ℝ) : d ∈ feasibleSales market ↔
    (∀ i, d i ∈ Icc 0 1) ∧ d 0 / 3 ≤ d 1 ∧ d 1 ≤ 3 * d 0 / 5 := by
  change _ ∧ 0 ≤ surplus market market.outside d ∧ surplus market market.competitor d ≤ 0 ↔ _
  rw [outside_surplus,competitor_surplus]
  constructor <;> rintro ⟨hb,h₁,h₂⟩ <;> exact ⟨hb,by linarith,by linarith⟩

theorem minSale_eq_low {d : Fin 2 → ℝ} (hd : d ∈ feasibleSales market) : minSale market d = d 1 := by
  obtain ⟨hb,_,hu⟩ := (feasible_iff _).1 hd
  refine le_antisymm (minSale_le _ _ _) (le_minSale _ _ fun i => ?_)
  fin_cases i
  · change d 1 ≤ d 0
    linarith [(hb 0).1]
  · exact le_rfl

theorem allocation_off_face {d : Fin 2 → ℝ} (hc : surplus market market.competitor d < 0) (c : ℝ) :
    allocationNet market c d = (1-c) * ((d 0+d 1)/2) := by
  rw [allocationNet,profit_eq,minimumFrequency,ite_eq_left hc]
  norm_num [mean,Fin.sum_univ_two]
  ring

theorem allocation_on_face {d : Fin 2 → ℝ} (hd : d ∈ feasibleSales market) (hC : surplus market market.competitor d = 0) (c : ℝ) :
    allocationNet market c d = 2*d 0/3 - c*(d 0/(3-d 0)) := by
  have he := (competitor_surplus d).symm.trans hC
  have eqn : d 1 = d 0/3 := by linarith
  have hx := (hd.1 0).2
  rw [allocationNet,profit_eq,minimumFrequency,ite_eq_right (not_lt.mpr hC.ge),faceFrequency,minSale_eq_low hd]
  norm_num [mean,Fin.sum_univ_two,eqn]
  field_simp [show 3-d 0 ≠ 0 by linarith,show (1-d 0/3) ≠ 0 by linarith]
  ring

theorem high_rates : limitRates market highOnly = ⟨3,1,1/3⟩ := by
  norm_num [limitRates,market,highOnly,promotedMean,competitiveMean,mixingRate,promotedMass,frequency,mean,Fin.sum_univ_two]

theorem high_sales : limitSales market highOnly = ![1,1/3] := by
  rw [limitSales,high_rates]
  funext i
  fin_cases i <;> norm_num [sales,highOnly]

theorem high_frequency : frequency highOnly = 1/2 := by norm_num [frequency_eq,highOnly]

theorem high_net (c : ℝ) : netProfit market c highOnly = 2/3-c/2 := by
  rw [netProfit,high_sales,profit_eq,high_frequency]; norm_num; ring

theorem high_welfare : realizedWelfare highOnly = 3 := by
  rw [realizedWelfare,high_sales,welfare,limitCompetitor,limitOutside,high_rates,high_frequency]
  norm_num [market,mean,Fin.sum_univ_two]

theorem zero_welfare : realizedWelfare 0 = 3 := by
  norm_num [realizedWelfare,limitSales,limitCompetitor,limitOutside,limitRates,market,sales,frequency,welfare,mean,Fin.sum_univ_two]

theorem same_sales_rule : limitSales market (lowFamily (1/3)) = limitSales market highOnly ∧
    frequency (lowFamily (1/3)) = 2/3 ∧ netProfit market (2/3) (lowFamily (1/3)) = 2/9 ∧
    realizedWelfare (lowFamily (1/3)) = 3 := by
  have ht : frequency (lowFamily (1/3)) = 2/3 := by norm_num [lowFamily,lowRule,frequency_eq]
  have hr : limitRates market (lowFamily (1/3)) = ⟨3,1,0⟩ := by
    norm_num [limitRates,market,promotedMean,frequency,promotedMass,mean,Fin.sum_univ_two,lowFamily,lowRule]
  have hs : limitSales market (lowFamily (1/3)) = ![1,1/3] := by
    rw [limitSales,hr]
    funext i
    fin_cases i <;> norm_num [sales,lowFamily,lowRule]
  exact ⟨hs.trans high_sales.symm,ht,by norm_num [netProfit,hs,profit_eq,ht],
    by rw [realizedWelfare,hs,welfare,limitCompetitor,limitOutside,hr,ht]; norm_num [market,mean,Fin.sum_univ_two]⟩

/-- Throughout the open direct-purchase regime the low-state promotion
probability controls both frequency and welfare. -/
theorem direct_accounting (t : Fraction) (hl : (1/3:ℝ) < t) (hu : (t:ℝ) < 3/5) :
    limitSales market (lowRule t) = ![1,(t:ℝ)] ∧ frequency (lowRule t) = (1+t)/2 ∧
      (∀ c, netProfit market c (lowRule t) = (1-c)*((1+t)/2)) ∧ realizedWelfare (lowRule t) = 2+3/2*(1-t) := by
  have ht : frequency (lowRule t) = (1+(t:ℝ))/2 := by norm_num [frequency_eq,lowRule]
  have hp : 0 < (1+(t:ℝ))/2 := by linarith
  have h1 : (1+(t:ℝ))/2 < 1 := by linarith
  have ha : promotedMean market (lowRule t) = 2/((1+(t:ℝ))/2) := by
    rw [promotedMean,ht]; norm_num [promotedMass,mean,market,lowRule,Fin.sum_univ_two]
  have hlo : market.outside < promotedMean market (lowRule t) := by
    rw [ha]; apply (lt_div_iff₀ hp).2; change (5/2:ℝ)*_ < _; linarith
  have hup : promotedMean market (lowRule t) < market.competitor := by
    rw [ha]; apply (div_lt_iff₀ hp).2; change _ < 3*_; linarith
  have hr : limitRates market (lowRule t) = ⟨promotedMean market (lowRule t),1,0⟩ := by
    simp [limitRates,ht,hp.ne',h1.ne,hlo.not_gt,hlo.ne',hup.le]
  have hs : limitSales market (lowRule t) = ![1,(t:ℝ)] := by
    rw [limitSales,hr]; funext i; fin_cases i <;> simp [sales,lowRule]
  refine ⟨hs,ht,fun c => ?_,?_⟩
  · rw [netProfit,hs,profit_eq,ht]; simp; ring
  · rw [realizedWelfare,hs,welfare,limitCompetitor,limitOutside,ht,hr]
    norm_num [market,mean,Fin.sum_univ_two]
    ring

end CQL.Prominence.CostExample
