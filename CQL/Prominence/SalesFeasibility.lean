module

public import CQL.Prominence.SalesDomain

/-! Every actual limiting sales allocation satisfies both source surplus inequalities
and uses at least the source least-frequency formula (G.14, pp. 125–126). -/

@[expose] public section
noncomputable section
open Set
namespace CQL.Prominence
variable {J : ℕ}

theorem zero_mem_feasibleSales (M : Market J) : 0 ∈ feasibleSales M :=
  ⟨fun _ => ⟨le_rfl,zero_le_one⟩,by simp,by simp⟩

theorem minimumFrequency_le_mean (M : Market J) {d : Fin J → ℝ} (h : d ∈ feasibleSales M) : minimumFrequency M d ≤ mean d := by
  unfold minimumFrequency
  split
  · exact le_rfl
  · exact faceFrequency_le_mean M h

private theorem scaled_sales (M : Market J) (τ : Rule J) (ht : 0 < frequency τ) (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1)
    (hO : M.outside ≤ promotedMean M τ) (hC : promotedMean M τ ≤ M.competitor) :
    sales τ b 0 ∈ feasibleSales M ∧ minimumFrequency M (sales τ b 0) ≤ frequency τ := by
  have eqn : sales τ b 0 = fun i => 0+b*(ruleVector τ i) := by funext i; simp [sales,ruleVector,mul_comm]
  have sur (c : ℝ) : surplus M c (sales τ b 0) = b * (J * (frequency τ * (promotedMean M τ-c))) := by
    rw [eqn,surplus_add_const,surplus_rule,surplusMoment_eq_frequency M c τ ht,zero_mul,zero_add]
  have hd : sales τ b 0 ∈ feasibleSales M := by
    refine ⟨fun i => ?_,?_,?_⟩
    · simp only [sales,mul_zero,add_zero]
      exact ⟨mul_nonneg (τ i).2.1 hb.1,(mul_le_mul_of_nonneg_left hb.2 (τ i).2.1).trans_eq (mul_one _) |>.trans (τ i).2.2⟩
    · rw [sur]; exact mul_nonneg hb.1 (mul_nonneg M.card_pos.le (mul_nonneg ht.le (sub_nonneg.mpr hO)))
    · rw [sur]; exact mul_nonpos_of_nonneg_of_nonpos hb.1 (mul_nonpos_of_nonneg_of_nonpos M.card_pos.le
        (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hC)))
  refine ⟨hd,(minimumFrequency_le_mean M hd).trans ?_⟩
  rw [mean_sales M τ b 0,mul_zero,add_zero]
  exact (mul_le_mul_of_nonneg_left hb.2 ht.le).trans_eq (mul_one _)

private theorem mixed_sales (M : Market J) (τ : Rule J) (ht : 0 < frequency τ) (hu : frequency τ < 1)
    (ha : M.competitor < promotedMean M τ) :
    sales τ 1 (mixingRate M τ) ∈ feasibleSales M ∧ minimumFrequency M (sales τ 1 (mixingRate M τ)) ≤ frequency τ := by
  let q := mixingRate M τ
  let H := surplusMoment M M.competitor (ruleVector τ)
  let d := sales τ 1 q
  have hq : q ∈ Ioo (0 : ℝ) 1 := mixingRate_mem ht hu ha
  have hH : 0 < H := by rw [show H = _ from surplusMoment_eq_frequency M _ τ ht]; exact mul_pos ht (sub_pos.mpr ha)
  have gap := M.mean_lt_outside.trans M.outside_lt_competitor
  have balance : q * (M.competitor-mean M.product+H) = H :=
    (eq_div_iff (add_pos (sub_pos.mpr gap) hH).ne').mp (mixingRate_eq_surplus M τ ht hu)
  have he (i : Fin J) : d i = q+(1-q)*(ruleVector τ i) := by unfold d sales ruleVector; ring
  have box (i : Fin J) : d i ∈ Icc 0 1 := by
    rw [he]
    exact ⟨add_nonneg hq.1.le (mul_nonneg (sub_nonneg.mpr hq.2.le) (τ i).2.1),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (τ i).2.2 (sub_nonneg.mpr hq.2.le))).trans_eq (by ring)⟩
  have hC : surplus M M.competitor d = 0 := by
    rw [funext he,surplus_add_const,surplus_one,surplus_rule]
    change q * (J * (mean M.product - M.competitor)) + (1-q) * (J*H) = 0
    linear_combination -(J:ℝ)*balance
  have hd : d ∈ feasibleSales M := ⟨box,by rw [outside_surplus_eq,hC,zero_add]; exact mul_nonneg (sub_nonneg.mpr M.outside_lt_competitor.le) (Finset.sum_nonneg fun i _ => (box i).1),hC.le⟩
  refine ⟨hd,?_⟩
  change minimumFrequency M d ≤ _
  simpa [minimumFrequency,hC] using faceFrequency_le_policy M τ hd q hq.2.le he

theorem limitSales_feasible_and_frequency (M : Market J) (τ : Rule J) :
    limitSales M τ ∈ feasibleSales M ∧ minimumFrequency M (limitSales M τ) ≤ frequency τ := by
  have zero_case (he : limitSales M τ = 0) : limitSales M τ ∈ feasibleSales M ∧ minimumFrequency M (limitSales M τ) ≤ frequency τ :=
    he.symm ▸ ⟨zero_mem_feasibleSales M, (minimumFrequency_zero M).le.trans (frequency_nonneg τ)⟩
  by_cases hend : frequency τ = 0 ∨ frequency τ = 1
  · apply zero_case
    funext i
    simp [limitSales,limitRates,hend,sales]
  have ht := lt_of_le_of_ne (frequency_nonneg τ) (fun he => hend (.inl he.symm))
  have hu := lt_of_le_of_ne (frequency_le_one M τ) (fun he => hend (.inr he))
  by_cases hl : promotedMean M τ < M.outside
  · apply zero_case
    funext i
    simp [limitSales,limitRates,hend,hl,sales]
  by_cases ho : promotedMean M τ = M.outside
  · simpa only [limitSales,limitRates,ite_eq_right hend,ite_eq_right hl,ite_eq_left ho] using
      scaled_sales M τ ht (1/2) ⟨by norm_num,by norm_num⟩ ho.ge (ho.le.trans M.outside_lt_competitor.le)
  by_cases hc : promotedMean M τ ≤ M.competitor
  · simpa only [limitSales,limitRates,ite_eq_right hend,ite_eq_right hl,ite_eq_right ho,ite_eq_left hc] using
      scaled_sales M τ ht 1 ⟨zero_le_one,le_rfl⟩ (le_of_not_gt hl) hc
  · simpa only [limitSales,limitRates,ite_eq_right hend,ite_eq_right hl,ite_eq_right ho,ite_eq_right hc] using
      mixed_sales M τ ht hu (lt_of_not_ge hc)

end CQL.Prominence
