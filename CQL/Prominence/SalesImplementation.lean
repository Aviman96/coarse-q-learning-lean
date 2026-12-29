module

public import CQL.Prominence.SalesFeasibility

/-! Exact least-frequency implementations on the open outside-surplus portion
and the closed competitor face, Appendix G.14, pp. 125–126. -/

@[expose] public section
noncomputable section
open Set
namespace CQL.Prominence
variable {J : ℕ}

theorem no_prominence_implementation (M : Market J) :
    ∃ τ : Rule J, frequency τ = 0 ∧ limitSales M τ = 0 ∧ minimumFrequency M 0 = 0 := by
  let τ : Rule J := fun _ => ⟨0,by norm_num,by norm_num⟩
  have ht : frequency τ = 0 := by simp [frequency,mean,τ]
  exact ⟨τ,ht,by funext i; simp [limitSales,limitRates,ht,sales],minimumFrequency_zero M⟩

/-- A sales vector with strictly positive outside surplus and strictly negative
competitor surplus is implemented by the sales vector itself as a stationary policy. -/
theorem open_sales_implementation (M : Market J) (d : Fin J → ℝ) (box : ∀ i, d i ∈ Icc 0 1)
    (hO : 0 < surplus M M.outside d) (hC : surplus M M.competitor d < 0) :
    ∃ τ : Rule J, ruleVector τ = d ∧ 0 < frequency τ ∧ frequency τ < 1 ∧
      promotedMean M τ ∈ Ioo M.outside M.competitor ∧ limitSales M τ = d ∧ frequency τ = mean d := by
  let τ : Rule J := fun i => ⟨d i,box i⟩
  have he : ruleVector τ = d := rfl
  have hp : 0 < frequency τ := by
    apply lt_of_le_of_ne (frequency_nonneg τ)
    intro h
    have hz : d = 0 := funext ((frequency_eq_zero_iff M τ).mp h.symm)
    simp [hz] at hO
  have hu : frequency τ < 1 := by
    apply lt_of_le_of_ne (frequency_le_one M τ)
    intro h
    have hz : d = 1 := funext ((frequency_eq_one_iff M τ).mp h)
    rw [hz,surplus_one] at hO
    exact (mul_neg_of_pos_of_neg M.card_pos (sub_neg.mpr M.mean_lt_outside)).not_gt hO
  have sur (c : ℝ) : surplus M c d = (J*frequency τ)*(promotedMean M τ-c) := by
    rw [← he,surplus_rule,surplusMoment_eq_frequency M c τ hp,mul_assoc]
  rw [sur] at hO hC
  have hw := mul_pos M.card_pos hp
  have hlow := sub_pos.mp (pos_of_mul_pos_right hO hw.le)
  have hhigh := sub_neg.mp (neg_of_mul_neg_right hC hw.le)
  refine ⟨τ,he,hp,hu,⟨hlow,hhigh⟩,?_,rfl⟩
  funext i
  simp [limitSales,limitRates,hp.ne',hu.ne,not_lt.mpr hlow.le,hlow.ne',hhigh.le,sales,τ]

private theorem competitor_face_implementation (M : Market J) (d : Fin J → ℝ) (hd : d ∈ feasibleSales M)
    (hO : 0 < surplus M M.outside d) (hC : surplus M M.competitor d = 0) :
    let q := minSale M d
    ∃ τ : Rule J, (∀ i, (τ i : ℝ) = (d i-q)/(1-q)) ∧ limitSales M τ = d ∧ frequency τ = minimumFrequency M d := by
  let q := minSale M d
  have hq0 : 0 ≤ q := le_minSale M d fun i => (hd.1 i).1
  have hq1 : q < 1 := minSale_lt_one M hd
  have den : 0 < 1-q := sub_pos.mpr hq1
  let τ : Rule J := fun i => ⟨(d i-q)/(1-q),div_nonneg (sub_nonneg.mpr (minSale_le M d i)) den.le,
    (div_le_one den).2 (sub_le_sub_right (hd.1 i).2 _)⟩
  have rep (i : Fin J) : d i = q+(1-q)*(ruleVector τ i) := by
    change d i = q+(1-q)*((d i-q)/(1-q))
    field_simp [den.ne']
    ring
  let H := surplusMoment M M.competitor (ruleVector τ)
  have balance : q*(mean M.product-M.competitor)+(1-q)*H = 0 := by
    apply (mul_eq_zero.mp (show (J:ℝ)*(q*(mean M.product-M.competitor)+(1-q)*H) = 0 from ?_)).resolve_left M.card_pos.ne'
    calc
      _ = surplus M M.competitor d := by rw [funext rep,surplus_add_const,surplus_one,surplus_rule]; ring
      _ = _ := hC
  have gap := M.mean_lt_outside.trans M.outside_lt_competitor
  have hp : 0 < frequency τ := by
    apply lt_of_le_of_ne (frequency_nonneg τ)
    intro he
    have hH : H = 0 := by rw [show H = _ from surplusMoment_eq M _ τ,promotedMass_of_frequency_zero M τ he.symm,he.symm]; ring
    have hq : q = 0 := (mul_eq_zero.mp (show q*(mean M.product-M.competitor)=0 by simpa [hH] using balance)).resolve_right (sub_ne_zero.mpr gap.ne)
    have hz : d = 0 := funext fun i => by simpa [hq,ruleVector,(frequency_eq_zero_iff M τ).mp he.symm] using rep i
    simp [hz] at hO
  have hu : frequency τ < 1 := by
    apply lt_of_le_of_ne (frequency_le_one M τ)
    intro he
    have hz : d = 1 := funext fun i => by simpa [ruleVector,(frequency_eq_one_iff M τ).mp he] using rep i
    rw [hz,surplus_one] at hO
    exact (mul_neg_of_pos_of_neg M.card_pos (sub_neg.mpr M.mean_lt_outside)).not_gt hO
  have hH : H = frequency τ*(promotedMean M τ-M.competitor) := surplusMoment_eq_frequency M _ τ hp
  have heq : limitSales M τ = d := by
    by_cases hq : q = 0
    · have he : H = 0 := by simpa [hq] using balance
      have ha : promotedMean M τ = M.competitor := sub_eq_zero.mp ((mul_eq_zero.mp (hH.symm.trans he)).resolve_left hp.ne')
      funext i
      rw [rep i]
      simp [limitSales,limitRates,hp.ne',hu.ne,ha,M.outside_lt_competitor.not_gt,M.outside_lt_competitor.ne',hq,sales,ruleVector]
    · have hs : 0 < (1-q)*H := by linarith [mul_pos (lt_of_le_of_ne hq0 (Ne.symm hq)) (sub_pos.mpr gap)]
      have hHp := pos_of_mul_pos_right hs den.le
      have ha : M.competitor < promotedMean M τ := sub_pos.mp (pos_of_mul_pos_right (hH ▸ hHp) hp.le)
      have hm : mixingRate M τ = q := by
        rw [mixingRate_eq_surplus M τ hp hu]
        change H/(M.competitor-mean M.product+H) = q
        apply (div_eq_iff (add_pos (sub_pos.mpr gap) hHp).ne').2
        linarith
      have ho := M.outside_lt_competitor.trans ha
      funext i
      rw [rep i]
      simp [limitSales,limitRates,hp.ne',hu.ne,ho.not_gt,ho.ne',ha.not_ge,hm,sales,ruleVector]
      ring
  refine ⟨τ,fun _ => rfl,heq,?_⟩
  rw [minimumFrequency,ite_eq_right (not_lt.mpr hC.ge),faceFrequency, ← show q = minSale M d from rfl]
  symm
  apply (div_eq_iff den.ne').2
  have hm := (congrArg mean (funext rep)).trans (mean_policy_mix M τ q)
  linarith

theorem positive_surplus_implementation (M : Market J) (d : Fin J → ℝ) (hd : d ∈ feasibleSales M)
    (hO : 0 < surplus M M.outside d) :
    let q := if surplus M M.competitor d < 0 then 0 else minSale M d
    ∃ τ : Rule J, (∀ i, (τ i : ℝ) = (d i-q)/(1-q)) ∧ limitSales M τ = d ∧ frequency τ = minimumFrequency M d := by
  by_cases hc : surplus M M.competitor d < 0
  · obtain ⟨τ,he,_,_,_,hs,ht⟩ := open_sales_implementation M d hd.1 hO hc
    exact ⟨τ,fun i => by simpa [hc,ruleVector] using congrFun he i,hs,by simpa [minimumFrequency,hc] using ht⟩
  · simpa only [ite_eq_right hc] using competitor_face_implementation M d hd hO (le_antisymm hd.2.2 (le_of_not_gt hc))

end CQL.Prominence
