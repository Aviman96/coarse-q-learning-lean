module

public import CQL.Prominence.RandomRegimes

/-! December G.6 and G.8. Recover the policy from limiting sales along
every sequence approaching a unique optimum. These arguments also apply to
the general G.5 implementations without uniqueness. -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

structure UniqueRandomSales (M : Market J) (d : Fin J → ℝ) : Prop where
  feasible : d ∈ randomSales M
  optimal : profit M d = randomValue M
  unique : ∀ x ∈ randomSales M, profit M x = randomValue M → x = d

theorem uniqueRandomSales_of_dominance (M : Market J) (hm : ∀ i, 0 < M.margin i)
    (d : Fin J → ℝ) (hd : d ∈ randomSales M) (dom : ∀ x ∈ randomSales M, x ≤ d) :
    UniqueRandomSales M d := by
  obtain ⟨z,hz,hv⟩ := (random_program_maximum M).1
  have eq := le_antisymm ((random_program_maximum M).2 ⟨d,hd,rfl⟩)
    (hv.ge.trans (profit_monotone M (dom z hz)))
  refine ⟨hd,eq,fun x hx he => ?_⟩
  apply le_antisymm (dom x hx)
  intro i
  exact le_of_not_gt fun h =>
    (profit_strict_of_positive M hm (dom x hx) ⟨i,h⟩).ne (he.trans eq.symm)

theorem compact_randomSales (M : Market J) : IsCompact (randomSales M) := by
  have eq : randomSales M = Icc (0 : Fin J → ℝ) 1 ∩ {d | 0 ≤ surplus M M.outside d} := by
    ext d
    exact ⟨fun h => ⟨⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩,h.2⟩,
      fun h => ⟨fun i => ⟨h.1.1 i,h.1.2 i⟩,h.2⟩⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_surplus _ _))

theorem UniqueRandomSales.converges {M : Market J} {d : Fin J → ℝ} (h : UniqueRandomSales M d)
    (p : ℕ → Rule J) (hp : Tendsto (randomProfit M ∘ p) atTop (𝓝 (randomValue M))) :
    Tendsto (limitSales M ∘ p) atTop (𝓝 d) := by
  apply (compact_randomSales M).tendsto_nhds_of_unique_mapClusterPt
    (.of_forall fun n => random_sales_feasible M (p n))
  intro x hx hcl
  obtain ⟨σ,hσ,hlim⟩ := hcl.tendsto_subseq
  exact h.unique x hx (tendsto_nhds_unique (((continuous_profit M).tendsto x).comp hlim)
    (hp.comp hσ.tendsto_atTop))

/-- The probability and payoff limits for a binding sale vector. -/
structure CoarseConvergence {α : Type*} (M : Market J) (p : α → Rule J) (l : Filter α)
    (d : Fin J → ℝ) : Prop where
  purchases : Tendsto (limitSales M ∘ p) l (𝓝 d)
  eventually_direct : ∀ᶠ n in l, promotedOnly M (p n)
  policy : Tendsto (ruleVector ∘ p) l (𝓝 d)
  valuation : Tendsto (fun n => (limitRates M (p n)).valuation) l (𝓝 M.outside)
  competitor : Tendsto (limitCompetitor M ∘ p) l (𝓝 (1 - mean d))
  outside : Tendsto (limitOutside M ∘ p) l (𝓝 0)
  payoff : Tendsto (capWelfare M ∘ p) l (𝓝 (M.competitor - (M.competitor-M.outside)*mean d))
  positive : 0 < 1 - mean d
  decline : M.competitor - (M.competitor-M.outside)*mean d < M.competitor

theorem binding_outcomes {α : Type*} {l : Filter α} (M : Market J) {p : α → Rule J}
    {d : Fin J → ℝ} (hd : ∀ i, d i ∈ Icc 0 1) (hb : surplus M M.outside d = 0)
    (i : Fin J) (hi : d i = 1) (hs : Tendsto (limitSales M ∘ p) l (𝓝 d)) :
    CoarseConvergence M p l d := by
  have hn : d ≠ 0 := by intro h; simp [h] at hi
  have hc := binding_competitor_negative M (fun k => (hd k).1) hn hb
  have dir : ∀ᶠ n in l, promotedOnly M (p n) := by
    filter_upwards [(tendsto_pi_nhds.mp hs i).eventually_const_lt
      (show 1/2 < d i by rw [hi]; norm_num),
      (((continuous_surplus M M.competitor).tendsto _).comp hs).eventually_lt_const hc] with n hh neg
    exact promotedOnly_of_sales M (p n) i hh neg
  have policy : Tendsto (ruleVector ∘ p) l (𝓝 d) :=
    hs.congr' (dir.mono fun _ h => h.sales_eq)
  have ht : 0 < mean d := div_pos (sale_sum_pos (fun k => (hd k).1) hn) M.card_pos
  have hu : mean d < 1 := by
    refine lt_of_le_of_ne (mean_le_one_of_box M hd) fun h => ?_
    have eq : d = 1 := funext ((frequency_eq_one_iff M (fun k => ⟨d k,hd k⟩)).mp h)
    rw [eq] at hb
    exact (negative_all_sales M).ne hb
  have freq : Tendsto (frequency ∘ p) l (𝓝 (mean d)) :=
    (continuous_stateMean.tendsto _).comp policy
  have comp : Tendsto (limitCompetitor M ∘ p) l (𝓝 (1 - mean d)) :=
    (freq.const_sub 1).congr' (dir.mono fun _ h => h.shares.1.symm)
  have out : Tendsto (limitOutside M ∘ p) l (𝓝 0) :=
    tendsto_const_nhds.congr' (dir.mono fun _ h => h.shares.2.symm)
  have mass := (continuous_stateMean.tendsto _).comp hs
  have sur := ((continuous_surplus M M.outside).tendsto _).comp hs
  rw [hb] at sur
  have value : Tendsto (fun n => (limitRates M (p n)).valuation) l (𝓝 M.outside) := by
    have q := (sur.div (mass.const_mul (J:ℝ)) (mul_pos M.card_pos ht).ne').add_const M.outside
    rw [zero_div,zero_add] at q
    apply q.congr'
    filter_upwards [mass.eventually_const_lt ht] with n pos
    simp only [Pi.div_apply,Function.comp_apply,limit_surplus_value]
    change 0 < mean (limitSales M (p n)) at pos
    field_simp [M.card_pos.ne']
    ring
  have eq : salesGap M d = (M.competitor-M.outside)*mean d := by
    rw [outside_surplus_eq] at hb
    rw [salesGap_eq,mean,← mul_div_assoc]
    congr 1
    linarith only [hb]
  have gap := ((continuous_salesGap M).tendsto _).comp hs
  rw [eq] at gap
  have pay : Tendsto (capWelfare M ∘ p) l (𝓝 (M.competitor-(M.competitor-M.outside)*mean d)) := by
    apply (gap.const_sub M.competitor).congr'
    exact dir.mono fun _ h => by
      simp only [Function.comp_apply,capWelfare_formula,h.shares.2,mul_zero,sub_zero]
  exact ⟨hs,dir,policy,value,comp,out,pay,sub_pos.mpr hu,
    sub_lt_self _ (mul_pos (sub_pos.mpr M.outside_lt_competitor) ht)⟩

end CQL.Prominence
