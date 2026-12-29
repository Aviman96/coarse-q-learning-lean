module

public import CQL.Prominence.CapExampleSharpness

/-! The welfare conclusions and the two population types in Proposition G.11;
November appendix lines 5746–5794, PDF pp. 121–122. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence

/-- At the fixed-rule high-sensitivity evaluation, a finest-partition consumer
who declines the brand buys the outside option on a promoted encounter and the
competitor on an unpromoted encounter. -/
def fineLimitWelfare {J : ℕ} (M : Market J) (τ : Rule J) : ℝ :=
  welfare M (fineSales M τ none)
    (mean fun i => (1-(τ i : ℝ)) * (1-(fineRates M i none).2))
    (mean fun i => (τ i : ℝ) * (1-(fineRates M i none).1))

def populationLimitWelfare {J : ℕ} (M : Market J) (τ : Rule J) (share : ℝ) : ℝ :=
  share * welfare M (limitSales M τ) (limitCompetitor M τ) (limitOutside M τ) +
    (1-share) * fineLimitWelfare M τ

namespace CapExample

def coarseWelfare (τ : Rule 3) : ℝ :=
  welfare market (limitSales market τ) (limitCompetitor market τ) (limitOutside market τ)

private def interiorWelfare (d : Fin 3 → ℝ) : ℝ := welfare market d (1-mean d) 0

private theorem interior_welfare {τ : Rule 3} (h : interiorPolicy τ) :
    coarseWelfare τ = interiorWelfare (ruleVector τ) := by
  simp only [coarseWelfare,interiorWelfare,interior_sales h,limitCompetitor,limitOutside,
    limitRates,h.1.ne',h.2.1.ne,false_or,ite_false,not_lt.mpr h.2.2.1.le,h.2.2.1.ne',h.2.2.2.le,
    ite_true,sub_zero,mul_one,sub_self,mul_zero]
  rfl

theorem coarse_welfare_limit {ρ : Fraction} (hρ : 0 < (ρ : ℝ)) (τ : ℕ → Rule 3)
    (hcap : ∀ n, frequency (τ n) ≤ ρ) (hp : Tendsto (coarseProfit ∘ τ) atTop (𝓝 (optimum ρ))) :
    Tendsto (coarseWelfare ∘ τ) atTop (𝓝 (11/10-effectiveCap ρ/10)) := by
  have hc : Continuous interiorWelfare := by unfold interiorWelfare welfare mean; fun_prop
  have he : interiorWelfare (optimalSales ρ) = 11/10-effectiveCap ρ/10 := by
    norm_num [interiorWelfare,optimalSales,welfare,mean,market,Fin.sum_univ_three]
    ring
  rw [← he]
  exact ((hc.tendsto _).comp (policy_limit hρ τ hcap hp)).congr'
    ((eventually_interior hρ τ hcap hp).mono fun _ hn => (interior_welfare hn).symm)

theorem coarse_welfare_lt_baseline {ρ : ℝ} (hρ : 0 < ρ) : 11/10-effectiveCap ρ/10 < 11/10 := by
  linarith [effectiveCap_pos hρ]

theorem fine_welfare (τ : Rule 3) :
    fineLimitWelfare market τ = 567/500 - ((τ 1 : ℝ) + (τ 2 : ℝ))/30 := by
  norm_num [fineLimitWelfare,welfare,mean,market,Fin.sum_univ_three,fineSales,fineRates,fineLimitRate,sales]
  ring

def baselineWelfare (share : ℝ) : ℝ := share*(11/10)+(1-share)*(567/500)
def welfareLoss (share ρ : ℝ) : ℝ := effectiveCap ρ * (share/10 + (1-share)*101/5010)

theorem baseline_welfare (share : ℝ) : populationLimitWelfare market noProminence share = baselineWelfare share := by
  have hc := (zero_cap_policy _ frequency_noProminence.le).2.2
  rw [populationLimitWelfare,hc,fine_welfare]
  simp [baselineWelfare,noProminence]

theorem population_welfare_limit (v : BranchFamily 3) (share ρ : Fraction) (hs : 0 < (share : ℝ))
    (hρ : 0 < (ρ : ℝ)) (τ : ℕ → Rule 3) (hcap : ∀ n, frequency (τ n) ≤ ρ)
    (hp : Tendsto (populationProfit market v share none ∘ τ) atTop (𝓝 (policyValue (populationProfit market v share none) (some ρ)))) :
    Tendsto (fun n => populationLimitWelfare market (τ n) share) atTop
      (𝓝 (baselineWelfare share - welfareLoss share ρ)) := by
  have h := (population_tendsto_iff v share ρ hs τ).mp hp
  have hc := coarse_welfare_limit hρ τ hcap h
  have ht := tendsto_pi_nhds.mp (policy_limit hρ τ hcap h)
  have fine := (tendsto_const_nhds (x := (567/500:ℝ))).sub (((ht 1).add (ht 2)).div_const 30)
  have limit := (hc.const_mul (share:ℝ)).add (fine.const_mul (1-(share:ℝ)))
  have he : baselineWelfare share - welfareLoss share ρ =
      share * (11/10-effectiveCap ρ/10) +
        (1-(share:ℝ))*(567/500-(optimalSales ρ 1+optimalSales ρ 2)/30) := by
    norm_num [baselineWelfare,welfareLoss,optimalSales]
    ring
  rw [he]
  exact limit.congr fun n => by rw [populationLimitWelfare,fine_welfare]; rfl

theorem population_welfare_lt_baseline (share : Fraction) {ρ : ℝ} (hρ : 0 < ρ) :
    baselineWelfare share - welfareLoss share ρ < baselineWelfare share := by
  have pos : 0 < (share:ℝ)/10+(1-(share:ℝ))*101/5010 := by linarith [share.2.1]
  exact sub_lt_self _ (mul_pos (effectiveCap_pos hρ) pos)

end CapExample
end CQL.Prominence
