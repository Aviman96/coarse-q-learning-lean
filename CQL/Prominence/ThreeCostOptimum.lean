module

public import CQL.Prominence.ThreeCostPolicies

/-! Proposition G.17 and the comparison in the main text. The cost band is
sufficient at its lower end and sharp at its upper end. -/
@[expose] public section
noncomputable section
open Set
namespace CQL.Prominence.ThreeCost

private theorem full_feedback {M : Market 3} (h : ThreeSetup M) {p : Rule 3}
    (he : effectiveHigh M p = 1) : p = highRule 1 := by
  have h₀ : (p 0:ℝ) = 1 := le_antisymm (p 0).2.2 (by simpa only [he] using effectiveHigh_le_first h p)
  rw [effectiveHigh] at he
  have hm := (div_eq_iff (sub_pos.mpr h.high).ne').1 he
  change 3 * (mean fun i => (M.product i-M.competitor)*(p i:ℝ)) = _ at hm
  norm_num [mean, Fin.sum_univ_three,h₀] at hm
  have hmpos := sub_pos.mpr h.medium_lt
  have hlpos := sub_pos.mpr (h.low.trans M.outside_lt_competitor)
  have both : (M.competitor-M.product 1)*(p 1:ℝ) + (M.competitor-M.product 2)*(p 2:ℝ) = 0 := by
    linarith only [hm]
  have hz := (add_eq_zero_iff_of_nonneg (mul_nonneg hmpos.le (p 1).2.1) (mul_nonneg hlpos.le (p 2).2.1)).mp both
  funext i
  fin_cases i <;> apply Subtype.ext
  · exact h₀
  · exact (mul_eq_zero.mp hz.1).resolve_left hmpos.ne'
  · exact (mul_eq_zero.mp hz.2).resolve_left hlpos.ne'

private theorem nonmixed_net_nonpos (M : Market 3) {m c : ℝ} (hm : 0 < m) (hmc : m ≤ c)
    (margins : ∀ i, M.margin i = m) (p : Rule 3)
    (hreg : (frequency p = 0 ∨ frequency p = 1) ∨ promotedMean M p ≤ M.competitor) :
    netProfit M c p ≤ 0 := by
  have hr : (limitRates M p).competitive = 0 ∧ (limitRates M p).promoted ≤ 1 := by
    by_cases he : frequency p = 0 ∨ frequency p = 1
    · simp [limitRates,he]
    have hc := hreg.resolve_left he
    simp only [limitRates,ite_eq_right he,ite_eq_left hc]
    split_ifs <;> norm_num
  rw [equal_margin_net M m c margins p,hr.1,mul_zero,add_zero]
  have hs := mul_le_mul_of_nonneg_left hr.2 (frequency_nonneg p)
  have hb := mul_le_mul_of_nonneg_left hs hm.le
  linarith only [hb,mul_nonneg (sub_nonneg.mpr hmc) (frequency_nonneg p)]

private theorem mixed_curve_bound {M : Market 3} (h : ThreeSetup M) {m c : ℝ} (hm : 0 < m)
    (hmc : m ≤ c) (margins : ∀ i, M.margin i = m) (p : Rule 3) (ht : 0 < frequency p)
    (hu : frequency p < 1) (ha : M.competitor < promotedMean M p) :
    0 < effectiveHigh M p ∧ netProfit M c p ≤ curve (threeRate M) m c (effectiveHigh M p) := by
  let x := effectiveHigh M p
  let q := threeRate M
  let b := q*x/(1-q+q*x)
  have hx : 0 < x := by
    apply div_pos _ (sub_pos.mpr h.high)
    rw [surplusMoment_eq_frequency M _ p ht]
    exact mul_pos (by norm_num) (mul_pos ht (sub_pos.mpr ha))
  have hq : q ∈ Ioo (0:ℝ) (1/2) := rate_range h
  have hd : 0 < 1-q+q*x := by linarith [hq.2,mul_pos hq.1 hx]
  have hb : 0 < b := div_pos (mul_pos hq.1 hx) hd
  have hc : m*(1-b)-c ≤ 0 := by linarith only [hmc,mul_pos hm hb]
  have hfreq : x/3 ≤ frequency p := by
    have hfirst : x ≤ (p 0:ℝ) := effectiveHigh_le_first h p
    norm_num [frequency,mean,Fin.sum_univ_three]
    linarith only [hfirst,(p 1).2.1,(p 2).2.1]
  have hcurve : m*b+(m*(1-b)-c)*(x/3) = curve q m c x := by
    dsimp only [b,curve]
    field_simp [hd.ne']
    ring
  refine ⟨hx,?_⟩
  calc netProfit M c p = m*b+(m*(1-b)-c)*frequency p := mixed_net h m c margins p ht hu ha
       _ ≤ m*b+(m*(1-b)-c)*(x/3) := add_le_add le_rfl (mul_le_mul_of_nonpos_left hfreq hc)
       _ = curve q m c x := hcurve

theorem high_outcomes {M : Market 3} (h : ThreeSetup M) (m c : ℝ) (margins : ∀ i, M.margin i = m) :
    let p : Rule 3 := deterministicRule {0}
    limitSales M p = ![1,threeRate M,threeRate M] ∧ (limitRates M p).valuation = M.competitor ∧
      netProfit M c p = (m*(1+2*threeRate M)-c)/3 ∧
      welfare M (limitSales M p) (limitCompetitor M p) (limitOutside M p) = M.competitor := by
  have ho := three_outcome h
  refine ⟨ho.sales_high,ho.valuation_high,?_,ho.welfare_high⟩
  rw [← highRule_one,high_net_curve h m c margins]
  exact curve_one _ _ _

/-- The actual high-only rule strictly beats every different stationary policy,
including at both ends of the closed band. -/
theorem unique_high {M : Market 3} (h : ThreeSetup M) {m c : ℝ} (hm : 0 < m)
    (margins : ∀ i, M.margin i = m) (hc : c ∈ Icc m (upperCost (threeRate M) m)) :
    ∀ p : Rule 3, p ≠ deterministicRule {0} → netProfit M c p < netProfit M c (deterministicRule {0}) := by
  let q := threeRate M
  have hq : q ∈ Ioo (0:ℝ) (1/2) := rate_range h
  have htarget : 0 < netProfit M c (deterministicRule {0}) := by
    rw [(high_outcomes h m c margins).2.2.1]
    have hpos : 0 < m*q*(1+2*q) := mul_pos (mul_pos hm hq.1) (by linarith [hq.1])
    have hu : c ≤ m*(1-q)*(1+2*q) := hc.2
    change 0 < (m*(1+2*q)-c)/3
    linarith only [hu,hpos]
  intro p hp
  by_cases he : frequency p = 0 ∨ frequency p = 1
  · exact (nonmixed_net_nonpos M hm hc.1 margins p (.inl he)).trans_lt htarget
  by_cases ha : M.competitor < promotedMean M p
  · have ht := lt_of_le_of_ne (frequency_nonneg p) (fun hn => he (.inl hn.symm))
    have hu := lt_of_le_of_ne (frequency_le_one M p) (fun hn => he (.inr hn))
    obtain ⟨hx,hbound⟩ := mixed_curve_bound h hm hc.1 margins p ht hu ha
    have hx' : effectiveHigh M p < 1 := lt_of_le_of_ne ((effectiveHigh_le_first h p).trans (p 0).2.2)
      (fun hfull => hp ((full_feedback h hfull).trans highRule_one))
    have hstrict := strict_below_full hq hm hc.2 ⟨hx.le,hx'⟩
    exact (hbound.trans_lt hstrict).trans_eq ((high_net_curve h m c margins 1).symm.trans
      (congrArg (netProfit M c) highRule_one))
  · exact (nonmixed_net_nonpos M hm hc.1 margins p (.inr (le_of_not_gt ha))).trans_lt htarget

/-- A physically feasible reduction in the high promotion probability strictly
improves profits at every cost above the stated upper endpoint. -/
theorem above_upper {M : Market 3} (h : ThreeSetup M) {m c : ℝ} (hm : 0 < m)
    (margins : ∀ i, M.margin i = m) (hc : upperCost (threeRate M) m < c) :
    ∃ x : Fraction, (x:ℝ) ∈ Ioo (0:ℝ) 1 ∧
      netProfit M c (deterministicRule {0}) < netProfit M c (highRule x) := by
  obtain ⟨x,hx,hg⟩ := reducing_high_improves (rate_range h) hm hc
  refine ⟨⟨x,hx.1.le,hx.2.le⟩,hx,?_⟩
  rw [← highRule_one,high_net_curve h m c margins,high_net_curve h m c margins]
  exact hg

theorem equal_margin_comparison {M : Market 3} (h : ThreeSetup M) {m : ℝ} (hm : 0 < m)
    (margins : ∀ i, M.margin i = m) :
    StrictOptimum (deterministicProfit M) {0,1} ∧ m < upperCost (threeRate M) m ∧
      netProfit M m (deterministicRule {0}) = 2*m*threeRate M/3 ∧ 0 < netProfit M m (deterministicRule {0}) := by
  have hq := rate_range h
  have he := (high_outcomes h m m margins).2.2.1
  have hn : netProfit M m (deterministicRule {0}) = 2*m*threeRate M/3 := by rw [he]; ring
  refine ⟨(three_optimum h).strict_pair.2 ?_,upperCost_gt hq hm,hn,?_⟩
  · rw [margins 2,margins 1]
    nlinarith only [mul_pos (show 0 < 1-2*threeRate M by linarith [hq.2]) hm]
  · rw [hn]; exact div_pos (mul_pos (mul_pos (by norm_num) hm) hq.1) (by norm_num)

end CQL.Prominence.ThreeCost
