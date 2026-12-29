module

public import CQL.Prominence.CapOutcomes

/-! G.9.p4 and the physical regimes of G.10. Profit near a positive optimum excludes
outside-option ties as well as zero purchases. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

theorem no_outside_of_strict_surplus (M : Market J) (p : Rule J) (hd : 0 < surplus M M.outside (limitSales M p)) :
    limitOutside M p = 0 := by
  have box := (limitSales_feasible_and_frequency M p).1.1
  have mass : 0 ≤ mean (limitSales M p) := div_nonneg (Finset.sum_nonneg fun i _ => (box i).1) M.card_pos.le
  rw [limit_surplus_value] at hd
  have above := sub_pos.mp (pos_of_mul_pos_left (pos_of_mul_pos_right hd M.card_pos.le) mass)
  unfold limitOutside
  by_cases ends : frequency p = 0 ∨ frequency p = 1
  · simp only [limitRates,ite_eq_left ends] at above
    exact (M.mean_lt_outside.not_gt above).elim
  by_cases lo : promotedMean M p < M.outside
  · simp [limitRates,ends,lo] at above
    exact (lo.not_gt above).elim
  by_cases atO : promotedMean M p = M.outside
  · simp [limitRates,ends,atO] at above
  by_cases hc : promotedMean M p ≤ M.competitor <;> simp [limitRates,ends,lo,atO,hc]

theorem welfare_of_strict_surplus (M : Market J) (p : Rule J) (hd : 0 < surplus M M.outside (limitSales M p)) :
    capWelfare M p = M.competitor-salesGap M (limitSales M p) := by
  rw [capWelfare_formula,no_outside_of_strict_surplus M p hd,mul_zero,sub_zero]

theorem at_outside_profit_le_half (M : Market J) (ρ : Fraction) (p : Rule J) (hp : p ∈ cappedRules ρ)
    (pos : 0 < frequency p) (one : frequency p < 1) (atO : promotedMean M p = M.outside) :
    capProfit M p ≤ directValue M ρ / 2 := by
  have moment (c : ℝ) : surplus M c (ruleVector p) = (J:ℝ)*(frequency p*(M.outside-c)) := by
    rw [surplus_rule,surplusMoment_eq_frequency M c p pos,atO]
  have hd : ruleVector p ∈ cappedDirect M ρ := by
    refine ⟨fun i => (p i).2,(direct_frequency_iff M ρ _).mp hp,?_,?_⟩
    · simp [moment]
    · rw [moment]
      exact mul_nonpos_of_nonneg_of_nonpos M.card_pos.le (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr M.outside_lt_competitor.le))
  have half : capProfit M p = profit M (ruleVector p) / 2 := by
    have sale : limitSales M p = fun i => ruleVector p i*(1/2) := by
      funext i; simp [limitSales,limitRates,pos.ne',one.ne,atO,sales,ruleVector]
    change mean _ = _
    rw [sale]
    change mean (fun i => M.margin i*(ruleVector p i*(1/2)))= _
    simp_rw [← mul_assoc]
    rw [mean_mul_const,profit]; ring
  exact half.le.trans (div_le_div_of_nonneg_right ((direct_maximum M ρ).2 ⟨_,hd,rfl⟩) (by norm_num))

/-- Every capped rule whose profit exceeds half the capped value has strictly positive outside surplus. -/
theorem positive_surplus_of_near_profit (M : Market J) (ρ : Fraction) (p : Rule J) (hp : p ∈ cappedRules ρ)
    (prof : capValue M ρ/2 < capProfit M p) : 0 < surplus M M.outside (limitSales M p) := by
  have positive : 0 < capProfit M p := (div_nonneg (cap_value_nonnegative M ρ) (by norm_num)).trans_lt prof
  have nonzero : limitSales M p ≠ 0 := by intro e; simp [capProfit,e] at positive
  by_cases ends : frequency p = 0 ∨ frequency p = 1
  · exact (nonzero (zero_sales_at_endpoints M p ends)).elim
  have pos := lt_of_le_of_ne (frequency_nonneg p) (fun ze => ends (.inl ze.symm))
  have one := lt_of_le_of_ne (frequency_le_one M p) (fun ze => ends (.inr ze))
  by_cases low : promotedMean M p < M.outside
  · exact (nonzero (funext fun i => by simp [limitSales,limitRates,ends,low,sales])).elim
  by_cases atO : promotedMean M p = M.outside
  · have below := at_outside_profit_le_half M ρ p hp pos one atO
    have le : directValue M ρ ≤ capValue M ρ := (le_max_left _ _).trans_eq (cap_value_eq_max M ρ).symm
    exact (prof.not_ge (below.trans (div_le_div_of_nonneg_right le (by norm_num)))).elim
  have above : M.outside < (limitRates M p).valuation := by
    by_cases hc : promotedMean M p ≤ M.competitor
    · simpa only [limitRates,ite_eq_right ends,ite_eq_right low,ite_eq_right atO,ite_eq_left hc] using lt_of_le_of_ne (le_of_not_gt low) (Ne.symm atO)
    · simpa only [limitRates,ite_eq_right ends,ite_eq_right low,ite_eq_right atO,ite_eq_right hc] using M.outside_lt_competitor
  have mass := sale_sum_pos (fun i => ((limitSales_feasible_and_frequency M p).1.1 i).1) nonzero
  rw [limit_surplus_value]
  exact mul_pos M.card_pos (mul_pos (sub_pos.mpr above) (div_pos mass M.card_pos))

theorem nonattainment_iff (M : Market J) (ρ : Fraction) :
    (¬∃ p ∈ cappedRules ρ, capProfit M p = capValue M ρ) ↔
    competitorValue M ρ < directValue M ρ ∧
      ∀ d ∈ cappedDirect M ρ, profit M d = directValue M ρ → surplus M M.outside d = 0 := by
  constructor
  · intro hn
    have cmp : competitorValue M ρ < directValue M ρ := by
      by_contra! h
      obtain ⟨p,hp,he,_⟩ := (neutral_attainment_iff M ρ).2 h
      exact hn ⟨p,hp,he⟩
    refine ⟨cmp,fun d hd he => ?_⟩
    apply le_antisymm (le_of_not_gt (fun pos => ?_)) hd.2.2.1
    obtain ⟨p,hp,_,sales⟩ := capped_direct_implementation M ρ d hd pos
    apply hn ⟨p,hp,?_⟩
    rw [capProfit,sales,he,cap_value_eq_max,max_eq_left cmp.le]
  · rintro ⟨cmp,every⟩ ⟨p,hp,he⟩
    have hB : 0 ≤ competitorValue M ρ := by simpa using (competitor_maximum M ρ).2 ⟨0,zero_mem_cappedCompetitor M ρ,rfl⟩
    have val := (cap_value_eq_max M ρ).trans (max_eq_left cmp.le)
    have positive : 0 < capValue M ρ := val ▸ hB.trans_lt cmp
    have near : capValue M ρ/2 < capProfit M p := by rw [he]; linarith
    rcases capped_actual_sales M ρ p hp with h|h
    · exact (positive_surplus_of_near_profit M ρ p hp near).ne' (every _ h (he.trans val))
    · have bound := (competitor_maximum M ρ).2 ⟨_,h,rfl⟩
      exact cmp.not_ge ((he.trans val).symm.le.trans bound)

end CQL.Prominence
