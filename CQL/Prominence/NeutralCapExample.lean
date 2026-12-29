module

public import CQL.Prominence.CapWelfareSharp

/-! A positive cap that preserves welfare. November appendix, lines 5518–5537,
physical p. 118. Both program values, their attaining allocations and the physical
policy are computed at the cap of one tenth. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence.NeutralCapExample

def market : Market 2 where
  product := ![3/2,0]
  margin := ![1,1/100]
  outside := 1
  competitor := 6/5
  mean_lt_outside := by norm_num [mean, Fin.sum_univ_two]
  outside_lt_competitor := by norm_num
  some_above_outside := ⟨0,by norm_num⟩
  margin_nonneg i := by fin_cases i <;> norm_num

def cap : Fraction := ⟨1/10,by norm_num,by norm_num⟩
def direct : Fin 2 → ℝ := ![4/25,1/25]
def calibrated : Fin 2 → ℝ := ![1/4,1/16]
def rule : Rule 2 := ![⟨1/5,by norm_num,by norm_num⟩,0]

private theorem objective (d : Fin 2 → ℝ) : profit market d = (d 0 + d 1/100)/2 := by
  norm_num [profit,mean,market,Fin.sum_univ_two]; ring

private theorem calibration (d : Fin 2 → ℝ) : surplus market market.competitor d = 3/10*d 0-6/5*d 1 := by
  norm_num [surplus,market,Fin.sum_univ_two]; ring

theorem direct_program : IsGreatest (profit market '' cappedDirect market cap) (401/5000) ∧
    direct ∈ cappedDirect market cap ∧ profit market direct = 401/5000 := by
  have feasible : direct ∈ cappedDirect market cap := by
    refine ⟨fun i => ?_,?_,?_,?_⟩
    · fin_cases i <;> norm_num [direct]
    all_goals norm_num [direct,cap,market,surplus,Fin.sum_univ_two]
  have exactValue : profit market direct = 401/5000 := by norm_num [objective,direct]
  refine ⟨⟨⟨direct,feasible,exactValue⟩,?_⟩,feasible,exactValue⟩
  rintro _ ⟨d,hd,rfl⟩
  have total := hd.2.1
  have rel := hd.2.2.2
  norm_num [cap,Fin.sum_univ_two] at total
  rw [calibration] at rel
  rw [objective]; linarith

theorem competitor_program : IsGreatest (profit market '' cappedCompetitor market cap) (401/3200) ∧
    calibrated ∈ cappedCompetitor market cap ∧ profit market calibrated = 401/3200 := by
  have feasible : calibrated ∈ cappedCompetitor market cap := by
    refine ⟨fun i => ?_,?_,fun i => ?_⟩
    · fin_cases i <;> norm_num [calibrated]
    · norm_num [calibration,calibrated]
    · fin_cases i <;> norm_num [cap,calibrated,Fin.sum_univ_two]
  have exactValue : profit market calibrated = 401/3200 := by norm_num [objective,calibrated]
  refine ⟨⟨⟨calibrated,feasible,exactValue⟩,?_⟩,feasible,exactValue⟩
  rintro _ ⟨d,hd,rfl⟩
  have total := hd.2.2 1
  have rel := hd.2.1
  norm_num [cap,Fin.sum_univ_two] at total
  rw [calibration] at rel
  rw [objective]; linarith

theorem program_values : directValue market cap = 401/5000 ∧ competitorValue market cap = 401/3200 ∧ capValue market cap = 401/3200 := by
  have a := (direct_maximum market cap).unique direct_program.1
  have b := (competitor_maximum market cap).unique competitor_program.1
  exact ⟨a,b,by rw [cap_value_eq_max,a,b]; norm_num⟩

theorem physical_outcomes : frequency rule = (cap:ℝ) ∧ (limitRates market rule).competitive = 1/16 ∧
    limitSales market rule = calibrated ∧ capProfit market rule = 401/3200 ∧ capWelfare market rule = 6/5 := by
  have sale : limitSales market rule = calibrated := by
    funext i; fin_cases i <;>
      norm_num [calibrated,limitSales,limitRates,mixingRate,competitiveMean,market,rule,sales,frequency,promotedMean,promotedMass,mean,Fin.sum_univ_two]
  refine ⟨by norm_num [cap,rule,frequency,mean,Fin.sum_univ_two],?_,sale,?_,?_⟩
  · norm_num [limitRates,mixingRate,competitiveMean,market,rule,sales,frequency,promotedMean,promotedMass,mean,Fin.sum_univ_two]
  · rw [capProfit,sale,competitor_program.2.2]
  · unfold capWelfare
    rw [sale]
    norm_num [welfare,calibrated,limitCompetitor,limitOutside,limitRates,mixingRate,competitiveMean,market,rule,frequency,promotedMean,promotedMass,mean,Fin.sum_univ_two]

/-- The displayed actual neutral rule attains the capped supremum, and every profit-approaching sequence preserves welfare. -/
theorem preserves_welfare : rule ∈ cappedRules cap ∧ capProfit market rule = capValue market cap ∧
    capWelfare market rule = market.competitor ∧ ∀ p : ℕ → Rule 2, capApproaching market cap p →
      Tendsto (capWelfare market ∘ p) atTop (𝓝 market.competitor) := by
  refine ⟨physical_outcomes.1.le,physical_outcomes.2.2.2.1.trans program_values.2.2.symm,physical_outcomes.2.2.2.2,?_⟩
  apply cap_neutral_of_competitor_wins market cap (by norm_num [cap])
  · rw [program_values.2.2]; norm_num
  · rw [program_values.1,program_values.2.1]; norm_num

end CQL.Prominence.NeutralCapExample
