module

public import CQL.Prominence.PolicyData

/-! The affine one-equality fibers at fixed sensitivity and in every branch of
G.2. Endpoint rules and the promoted-mean tie at the outside payoff are explicit. -/

@[expose] public section
noncomputable section
open Set

namespace CQL.Prominence

variable {J : ℕ}

/-- The promoted surplus moment, normalized by the number of states. -/
def surplusMoment (M : Market J) (c : ℝ) := weightedPolicy (fun i => M.product i - c)

theorem surplusMoment_eq (M : Market J) (c : ℝ) (τ : Rule J) :
    surplusMoment M c (ruleVector τ) = promotedMass M τ - frequency τ * c := by
  change mean (fun i => (M.product i-c)*(τ i : ℝ)) = _
  simp_rw [sub_mul, mul_comm (M.product _) _, mul_comm c _]
  rw [mean_sub, mean_mul_const]
  rfl

theorem surplusMoment_eq_frequency (M : Market J) (c : ℝ) (τ : Rule J) (hT : 0 < frequency τ) :
    surplusMoment M c (ruleVector τ) = frequency τ * (promotedMean M τ - c) := by
  rw [surplusMoment_eq,mul_sub,promoted_moment M τ hT]

theorem mixingRate_eq_surplus (M : Market J) (τ : Rule J) (hT : 0 < frequency τ) (hT' : frequency τ < 1) :
    mixingRate M τ = surplusMoment M M.competitor (ruleVector τ) /
      (M.competitor - mean M.product + surplusMoment M M.competitor (ruleVector τ)) := by
  rw [mixingRate, ← surplusMoment_eq_frequency M _ τ hT, surplusMoment_eq]
  congr 1
  rw [mul_sub, competitive_moment M τ hT']
  ring

private theorem zero_rule_count (M : Market J) (τ : Rule J) (hend : frequency τ = 0 ∨ frequency τ = 1) :
    fractionalCount τ = 0 := by
  rcases hend with h | h
  · simp [fractionalCount, fractionalCoordinates, ruleVector, (frequency_eq_zero_iff M τ).mp h]
  · simp [fractionalCount, fractionalCoordinates, ruleVector, (frequency_eq_one_iff M τ).mp h]

private def lowerPromotedRate (M : Market J) (a : ℝ) : ℝ :=
  if a < M.outside then 0 else if a = M.outside then 1/2 else 1

private theorem lower_sales (M : Market J) (a : ℝ) (ha : a ≤ M.competitor) (z : Rule J)
    (hz : surplusMoment M a (ruleVector z) = 0) : limitSales M z = sales z (lowerPromotedRate M a) 0 := by
  by_cases hzero : frequency z = 0
  · funext i
    simp [limitSales,limitRates,hzero,sales,(frequency_eq_zero_iff M z).mp hzero]
  by_cases hone : frequency z = 1
  · have he : a = mean M.product := by
      rw [surplusMoment_eq,promotedMass_of_frequency_one M z hone,hone,one_mul] at hz
      exact (sub_eq_zero.mp hz).symm
    simp [limitSales,limitRates,hone,lowerPromotedRate,he,M.mean_lt_outside]
  have hpos := lt_of_le_of_ne (frequency_nonneg z) (Ne.symm hzero)
  have he := (mul_eq_zero.mp ((surplusMoment_eq_frequency M a z hpos).symm.trans hz)).resolve_left hpos.ne'
  have eqn : promotedMean M z = a := sub_eq_zero.mp he
  by_cases hl : a < M.outside <;> by_cases hm : a = M.outside <;>
    simp [limitSales,limitRates,hzero,hone,eqn,hl,hm,ha,lowerPromotedRate]

private theorem upper_sales (M : Market J) (H : ℝ) (hH : 0 < H) (z : Rule J)
    (hz : surplusMoment M M.competitor (ruleVector z) = H) :
    limitSales M z = sales z 1 (H / (M.competitor - mean M.product + H)) := by
  have hzero : frequency z ≠ 0 := by
    intro he
    rw [surplusMoment_eq,promotedMass_of_frequency_zero M z he,he] at hz
    linarith
  have hone : frequency z ≠ 1 := by
    intro he
    rw [surplusMoment_eq,promotedMass_of_frequency_one M z he,he] at hz
    linarith [M.mean_lt_outside,M.outside_lt_competitor]
  have hpos := lt_of_le_of_ne (frequency_nonneg z) (Ne.symm hzero)
  have hup := lt_of_le_of_ne (frequency_le_one M z) hone
  have hdiff : M.competitor < promotedMean M z := by
    have hh : 0 < frequency z * (promotedMean M z - M.competitor) := by
      rwa [← surplusMoment_eq_frequency M _ z hpos,hz]
    exact sub_pos.mp (pos_of_mul_pos_right hh hpos.le)
  have hO := M.outside_lt_competitor.trans hdiff
  simp [limitSales,limitRates,hzero,hone,not_lt.mpr hO.le,hO.ne',not_le.mpr hdiff,
    mixingRate_eq_surplus M z hpos hup,hz]

/-- At the infinite-sensitivity evaluation, one linear surplus row freezes the
actual limiting sales formula on the entire box fiber through any interior rule. -/
theorem sales_single_fiber (M : Market J) (τ : Rule J) (hT : 0 < frequency τ) :
    ∃ (row : (Fin J → ℝ) →ₗ[ℝ] ℝ) (A B : ℝ), ∀ z : Rule J,
      row (ruleVector z) = row (ruleVector τ) → limitSales M z = sales z A B := by
  let a := promotedMean M τ
  by_cases ha : a ≤ M.competitor
  · refine ⟨surplusMoment M a,lowerPromotedRate M a,0,fun z hz => lower_sales M a ha z ?_⟩
    rw [hz,surplusMoment_eq_frequency M _ τ hT,show promotedMean M τ = a from rfl,sub_self,mul_zero]
  · let H := surplusMoment M M.competitor (ruleVector τ)
    have hp : 0 < H := by rw [show H = _ from surplusMoment_eq_frequency M _ τ hT]; exact mul_pos hT (sub_pos.mpr (lt_of_not_ge ha))
    exact ⟨surplusMoment M M.competitor,1,H/(M.competitor-mean M.product+H),fun z hz => upper_sales M H hp z hz⟩

/-- The scalar G.1 equation at a fixed finite sensitivity is constant on its
one-row calibration fiber, including any endpoint feasible for this row. -/
theorem finite_value_fiber {M : Market J} {v : BranchFamily J} (hv : IsFamily M v) (τ : Rule J) (β : Sensitivity)
    (z : Rule J) (hz : surplusMoment M (v τ β) (ruleVector z) = surplusMoment M (v τ β) (ruleVector τ)) :
    v z β = v τ β := by
  let w := v τ β
  simp only [surplusMoment_eq] at hz
  have he : frequency z * w - promotedMass M z = frequency τ * w - promotedMass M τ := by linear_combination -hz
  have fix : residual M z β w = 0 := by
    rw [residual,he]
    exact (residual_zero_iff M τ β w).2 (hv τ β)
  exact (existsUnique_fixed M z β).unique (hv z β) ((residual_zero_iff M z β w).1 fix)

/-- A one-state-randomizing replacement weakly improves profit and, on a profit
tie, uses no more prominence. The inequality remains valid even with payoff ties. -/
theorem one_state_improvement {M : Market J} {v : BranchFamily J} (hv : IsFamily M v)
    (share : ℝ) (e : Evaluation) (τ : Rule J) : ∃ z : Rule J,
    fractionalCount z ≤ 1 ∧ populationProfit M v share e τ ≤ populationProfit M v share e z ∧
    (populationProfit M v share e τ = populationProfit M v share e z → frequency z ≤ frequency τ) := by
  by_cases hend : frequency τ = 0 ∨ frequency τ = 1
  · exact ⟨τ, by rw [zero_rule_count M τ hend]; decide,le_rfl,fun _ => le_rfl⟩
  have fiber : ∃ (row c : (Fin J → ℝ) →ₗ[ℝ] ℝ) (b : ℝ), ∀ z : Rule J,
      row (ruleVector z) = row (ruleVector τ) → populationProfit M v share e z = c (ruleVector z) + b := by
    cases e with
    | some β =>
      let A := promotedRate M β (v τ β)
      let B := competitiveRate M β (v τ β)
      refine ⟨surplusMoment M (v τ β),profitSlope M share (some β) A B,profitIntercept M share (some β) B,?_⟩
      intro z hz
      simpa only [coarseRates,finite_value_fiber hv τ β z hz] using populationProfit_affine M v z share (some β)
    | none =>
      obtain ⟨row,A,B,hs⟩ := sales_single_fiber M τ (lt_of_le_of_ne (frequency_nonneg τ) (fun he => hend (.inl he.symm)))
      refine ⟨row,profitSlope M share none A B,profitIntercept M share none B,?_⟩
      intro z hz
      change share * profit M (limitSales M z) + _ = _
      rw [hs z hz]
      exact profit_fixed_rates M z share none A B
  obtain ⟨row,c,b,hf⟩ := fiber
  obtain ⟨z,he,hn,hm,ht⟩ := sparse_moment_rule (k := 1) (fun _ => row) c (-weightedPolicy 1) τ
  have hz := hf z (he 0)
  have hτ := hf τ rfl
  refine ⟨z,hn,by rw [hτ,hz]; exact add_le_add (hm τ (fun _ => rfl)) le_rfl, ?_⟩
  intro eqn
  rw [hτ,hz] at eqn
  simpa only [LinearMap.neg_apply, weightedPolicy_one, neg_le_neg_iff] using ht τ (fun _ => rfl) (add_right_cancel eqn)

end CQL.Prominence
