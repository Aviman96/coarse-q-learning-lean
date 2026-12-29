module

public import CQL.Prominence.CapExampleWelfare

/-! The real-parameter implementation and the outside-option tie of Proposition
G.11, Appendix pp. 119–122. These supplement its decreasing-sequence statement. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence.CapExample

private theorem reducedLow_feasible (ρ : Fraction) (ε : ℝ) (hε : ε ∈ Icc 0 1) :
    (∀ i, reducedLowPolicy ρ ε i ∈ Icc 0 1) ∧ mean (reducedLowPolicy ρ ε) ≤ ρ := by
  let r := effectiveCap ρ
  have hr : 0 ≤ r := le_min ρ.2.1 (by norm_num)
  have hc : r ≤ (ρ:ℝ) := min_le_left _ _
  have hx : r ≤ 167/400 := min_le_right _ _
  have hlo : 0 ≤ (1-ε)*(101*r/167) := mul_nonneg (sub_nonneg.mpr hε.2) (by positivity)
  have hhi : (1-ε)*(101*r/167) ≤ 101*r/167 := by nlinarith [mul_nonneg hε.1 hr]
  constructor
  · intro i
    fin_cases i <;> norm_num [reducedLowPolicy,←show r = effectiveCap ρ from rfl,mem_Icc] <;> constructor <;> linarith
  · rw [mean_three]
    norm_num [reducedLowPolicy,←show r = effectiveCap ρ from rfl]
    linarith

/-- One policy family over real epsilon. All parameters in (0,1] satisfy the cap.
Its actual sales equal the prescribed policy on the interval (0,167/303). -/
theorem real_parameter_implementation (ρ : Fraction) (hρ : 0 < (ρ:ℝ)) :
    ∃ τ : ℝ → Rule 3,
      (∀ ε ∈ Ioc (0:ℝ) 1, ruleVector (τ ε) = reducedLowPolicy ρ ε ∧ frequency (τ ε) ≤ ρ) ∧
      (∀ ε ∈ Ioo (0:ℝ) (167/303), interiorPolicy (τ ε) ∧ limitSales market (τ ε) = ruleVector (τ ε)) ∧
      Tendsto (coarseProfit ∘ τ) (𝓝[>] (0:ℝ)) (𝓝 (optimum ρ)) ∧
      Tendsto (ruleVector ∘ τ) (𝓝[>] (0:ℝ)) (𝓝 (optimalSales ρ)) := by
  let τ (ε : ℝ) : Rule 3 := if h : ε ∈ Icc 0 1 then
    fun i => ⟨reducedLowPolicy ρ ε i,(reducedLow_feasible ρ ε h).1 i⟩ else noProminence
  have he (ε : ℝ) (h : ε ∈ Icc 0 1) : ruleVector (τ ε) = reducedLowPolicy ρ ε := by
    unfold τ
    split <;> rfl
  have hi (ε : ℝ) (h : ε ∈ Ioo (0:ℝ) (167/303)) :
      interiorPolicy (τ ε) ∧ limitSales market (τ ε) = ruleVector (τ ε) := by
    have hu : ε ∈ Icc 0 1 := ⟨h.1.le,by linarith [h.2]⟩
    obtain ⟨z,hz,_,hc,hs⟩ := reduction_implementation ρ hρ ε h.1 h.2
    have eqn : z = τ ε := funext fun i => Subtype.ext (congrFun (hz.trans (he ε hu).symm) i)
    exact eqn ▸ ⟨hc,hs.trans hz.symm⟩
  have hi' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0:ℝ) (167/303) := by
    have low : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi 0 := self_mem_nhdsWithin
    filter_upwards [low,(eventually_lt_nhds (by norm_num : (0:ℝ)<167/303)).filter_mono nhdsWithin_le_nhds] with x hx hy
    exact ⟨hx,hy⟩
  have hv : Tendsto (ruleVector ∘ τ) (𝓝[>] (0:ℝ)) (𝓝 (optimalSales ρ)) :=
    ((reducedLowPolicy_tendsto ρ).mono_left nhdsWithin_le_nhds).congr'
      (hi'.mono fun ε h => (he ε ⟨h.1.le,by linarith [h.2]⟩).symm)
  refine ⟨τ,fun ε h => ⟨he _ ⟨h.1.le,h.2⟩,?_⟩,hi,?_,hv⟩
  · change mean (ruleVector (τ ε)) ≤ _
    rw [he _ ⟨h.1.le,h.2⟩]
    exact (reducedLow_feasible ρ ε ⟨h.1.le,h.2⟩).2
  · rw [← optimal_profit]
    have hc : Continuous (profit market) := by unfold profit mean; fun_prop
    exact ((hc.tendsto _).comp hv).congr' (hi'.mono fun ε h => congrArg (profit market) (hi ε h).2.symm)

theorem limiting_rule_tie (ρ : Fraction) (hρ : 0 < (ρ:ℝ)) :
    ∃ τ : Rule 3, frequency τ ≤ ρ ∧ ruleVector τ = optimalSales ρ ∧
      promotedMean market τ = market.outside ∧ (∀ i, limitSales market τ i = (τ i:ℝ)/2) ∧
      coarseProfit τ = optimum ρ / 2 := by
  have eqn : reducedLowPolicy ρ 0 = optimalSales ρ := by simp [reducedLowPolicy,optimalSales]
  obtain ⟨hb,hm⟩ := reducedLow_feasible ρ 0 ⟨le_rfl,zero_le_one⟩
  rw [eqn] at hb hm
  let τ : Rule 3 := fun i => ⟨optimalSales ρ i,hb i⟩
  have hz : ruleVector τ = optimalSales ρ := rfl
  have hf : frequency τ = effectiveCap ρ := by
    change mean (optimalSales ρ) = _; rw [mean_three]; norm_num [optimalSales]; ring
  have hp := hf.symm ▸ effectiveCap_pos hρ
  have hu : frequency τ < 1 := hf.le.trans_lt ((min_le_right _ _).trans_lt (by norm_num : (167/400:ℝ)<1))
  have ho : surplus market market.outside (ruleVector τ) = 0 := by
    rw [hz,outside_surplus]; norm_num [optimalSales]; ring
  rw [surplus_rule,surplusMoment_eq_frequency _ _ _ hp] at ho
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ho).resolve_left market.card_pos.ne')).resolve_left hp.ne')
  have hs (i : Fin 3) : limitSales market τ i = (τ i:ℝ)/2 := by simp [limitSales,limitRates,hp.ne',hu.ne,ha,sales,div_eq_mul_inv]
  refine ⟨τ,hm,hz,ha,hs,?_⟩
  rw [coarseProfit,←optimal_profit,profit_three,profit_three,hs,hs,hs]
  change ((optimalSales ρ 0 / 2 + optimalSales ρ 1 / 2) / 1000 + optimalSales ρ 2 / 2) / 3 = _
  ring

end CQL.Prominence.CapExample
