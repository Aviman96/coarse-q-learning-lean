module

public import CQL.Prominence.ThreeCostCurve

/-! Proposition G.17. Physical purchase rates and net profits on the positive
competitive-surplus fibers and on the high-product-only curve. -/
@[expose] public section
noncomputable section
open Set
namespace CQL.Prominence.ThreeCost

/-- Promote the high product with probability `x` and each other product with probability zero. -/
def highRule (x : Fraction) : Rule 3 := ![x,0,0]

/-- High-state probability generating the same competitive feedback as the given rule. -/
def effectiveHigh (M : Market 3) (p : Rule 3) : ℝ :=
  3 * surplusMoment M M.competitor (ruleVector p) / (M.product 0 - M.competitor)

theorem highRule_one : highRule 1 = deterministicRule {0} := by
  funext i
  fin_cases i <;> apply Subtype.ext <;> simp [highRule]

theorem high_frequency (x : Fraction) : frequency (highRule x) = (x:ℝ)/3 := by
  norm_num [frequency,mean,highRule,Fin.sum_univ_three]

private theorem feedback_coordinates (M : Market 3) (p : Rule 3) :
    3 * surplusMoment M M.competitor (ruleVector p) = (M.product 0-M.competitor)*(p 0:ℝ) -
      (M.competitor-M.product 1)*(p 1:ℝ) - (M.competitor-M.product 2)*(p 2:ℝ) := by
  change 3 * (mean fun i => (M.product i-M.competitor)*(p i:ℝ)) = _
  norm_num [mean, Fin.sum_univ_three]
  ring

private theorem scaled_feedback {M : Market 3} (h : ThreeSetup M) (p : Rule 3) :
    (M.product 0-M.competitor)*effectiveHigh M p = 3*surplusMoment M M.competitor (ruleVector p) := by
  unfold effectiveHigh
  field_simp [(sub_pos.mpr h.high).ne']

theorem effectiveHigh_le_first {M : Market 3} (h : ThreeSetup M) (p : Rule 3) :
    effectiveHigh M p ≤ (p 0:ℝ) := by
  apply (div_le_iff₀ (sub_pos.mpr h.high)).2
  rw [feedback_coordinates]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h.medium_lt.le) (p 1).2.1,
    mul_nonneg (sub_nonneg.mpr (h.low.trans M.outside_lt_competitor).le) (p 2).2.1]

theorem high_feedback {M : Market 3} (h : ThreeSetup M) (x : Fraction) :
    effectiveHigh M (highRule x) = x := by
  rw [effectiveHigh,feedback_coordinates]
  change ((M.product 0-M.competitor)*(x:ℝ) - _*0 - _*0)/(M.product 0-M.competitor) = x
  simp only [mul_zero,sub_zero]
  field_simp [(sub_pos.mpr h.high).ne']

private theorem normalized_mixing {M : Market 3} (h : ThreeSetup M) (p : Rule 3)
    (ht : 0 < frequency p) (hu : frequency p < 1) (hx : 0 ≤ effectiveHigh M p) :
    let x := effectiveHigh M p
    let q := threeRate M
    mixingRate M p = q*x/(1-q+q*x) := by
  let x := effectiveHigh M p
  let q := threeRate M
  let k := 2*M.competitor-M.product 1-M.product 2
  let H := surplusMoment M M.competitor (ruleVector p)
  have hk : 0 < k := by dsimp [k]; linarith [h.medium_lt,h.low,M.outside_lt_competitor]
  have hq : q ∈ Ioo (0:ℝ) (1/2) := rate_range h
  have hd : 0 < 1-q+q*x := by linarith [hq.2,mul_nonneg hq.1.le hx]
  have qk : q*k = M.product 0-M.competitor := div_mul_cancel₀ _ hk.ne'
  have hk0 : k*(1-q) = 3*(M.competitor-mean M.product) := by
    have he : k - (M.product 0-M.competitor) = 3*(M.competitor-mean M.product) := by
      norm_num [k, mean,Fin.sum_univ_three]; ring
    linarith only [qk,he]
  have hn : k*(q*x) = 3*H := by
    rw [← scaled_feedback h p,← qk]
    ring
  have hden : k*(1-q+q*x) = 3*(M.competitor-mean M.product+H) := by
    linarith only [hk0,hn]
  have hd' : 0 < M.competitor-mean M.product+H := by linarith only [hden,mul_pos hk hd]
  change mixingRate M p = q*x/(1-q+q*x)
  rw [mixingRate_eq_surplus M p ht hu]
  apply (div_eq_div_iff hd'.ne' hd.ne').2
  change H*(1-q+q*x) = q*x*(M.competitor-mean M.product+H)
  linear_combination -(1-q+q*x)/3 * hn + (q*x)/3 * hden

theorem equal_margin_net (M : Market 3) (m c : ℝ) (hm : ∀ i, M.margin i = m) (p : Rule 3) :
    let r := limitRates M p
    netProfit M c p = m*(frequency p*r.promoted+(1-frequency p)*r.competitive)-c*frequency p := by
  have hprofit : profit M (limitSales M p) = mean (limitSales M p)*m := by
    rw [← mean_mul_const]
    unfold profit
    exact congrArg mean (funext fun i => by rw [hm i,mul_comm])
  rw [netProfit,hprofit,limitSales,mean_sales M,mul_comm _ m]

/-- At every mixed policy the objective depends affinely on the physical frequency
once the competitive purchase rate is fixed. -/
theorem mixed_net {M : Market 3} (h : ThreeSetup M) (m c : ℝ) (hm : ∀ i, M.margin i = m)
    (p : Rule 3) (ht : 0 < frequency p) (hu : frequency p < 1) (ha : M.competitor < promotedMean M p) :
    let x := effectiveHigh M p
    let q := threeRate M
    let b := q*x/(1-q+q*x)
    netProfit M c p = m*b + (m*(1-b)-c)*frequency p := by
  have hx : 0 < effectiveHigh M p := by
    apply div_pos _ (sub_pos.mpr h.high)
    rw [surplusMoment_eq_frequency M _ p ht]
    exact mul_pos (by norm_num) (mul_pos ht (sub_pos.mpr ha))
  dsimp only
  rw [equal_margin_net M m c hm p,limitRates_of_promotedMean_gt ht hu ha,normalized_mixing h p ht hu hx.le]
  ring

/-- The G.2 purchase law, evaluated on the actual physical high-state-only policy,
agrees with (G.61) throughout the full probability interval. -/
theorem high_net_curve {M : Market 3} (h : ThreeSetup M) (m c : ℝ) (hm : ∀ i, M.margin i = m)
    (x : Fraction) : netProfit M c (highRule x) = curve (threeRate M) m c x := by
  by_cases hz : (x:ℝ) = 0
  · have hf : frequency (highRule x) = 0 := by rw [high_frequency,hz]; norm_num
    rw [netProfit,limitSales_endpoint (Or.inl hf),hf,hz]
    simp [curve,profit,mean]
  have hp := lt_of_le_of_ne x.2.1 (Ne.symm hz)
  have ht : 0 < frequency (highRule x) := by rw [high_frequency]; positivity
  have hu : frequency (highRule x) < 1 := by rw [high_frequency]; linarith [x.2.2]
  have he : promotedMean M (highRule x) = M.product 0 := by
    rw [promotedMean,high_frequency]
    norm_num [promotedMass,highRule,mean,Fin.sum_univ_three]
    field_simp
  have ha := he.symm ▸ h.high
  rw [mixed_net h m c hm (highRule x) ht hu ha,high_feedback h x,high_frequency]
  have hq := rate_range h
  have hd : 0 < 1-threeRate M+threeRate M*(x:ℝ) := by linarith [hq.2,mul_nonneg hq.1.le x.2.1]
  unfold curve
  field_simp [hd.ne']
  ring

end CQL.Prominence.ThreeCost
