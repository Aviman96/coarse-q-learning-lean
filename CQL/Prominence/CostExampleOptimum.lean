module

public import CQL.Prominence.CostExample

/-! G.16.p1. The least-cost allocation program splits into the competitor
line and its complement. At the lower threshold the competing boundary
allocation has zero outside surplus. At the upper threshold the competitor
line has a unique maximum even though its slope vanishes at the endpoint. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace CQL.Prominence.CostExample

private theorem face_difference (c x : ℝ) (hx : x ≤ 1) :
    (2/3-c/2) - (2*x/3-c*(x/(3-x))) = (1-x) * (2/3 - (3*c)/(2*(3-x))) := by
  field_simp [show 3-x ≠ 0 by linarith]
  ring

private theorem face_comparison {c x : ℝ} (hc : c ≤ 8/9) (hx : x ≤ 1) :
    2*x/3-c*(x/(3-x)) ≤ 2/3-c/2 ∧ (2*x/3-c*(x/(3-x)) = 2/3-c/2 → x = 1) := by
  rcases eq_or_lt_of_le hx with rfl | hl
  · constructor <;> ring_nf <;> simp
  · have hden : 0 < 2*(3-x) := by linarith
    have hpos : (3*c)/(2*(3-x)) < 2/3 := by apply (div_lt_iff₀ hden).2; linarith
    have hd := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hpos)
    rw [← face_difference c x hx] at hd
    exact ⟨(sub_pos.mp hd).le,fun he => False.elim ((sub_pos.mp hd).ne he)⟩

private theorem threshold {c : ℝ} (hc : 4/9 ≤ c) : (1-c)*(4/5) ≤ 2/3-c/2 := by linarith

theorem allocation_bound {c : ℝ} (hc : c ∈ Icc (4/9) (8/9)) {d : Fin 2 → ℝ} (hd : d ∈ feasibleSales market) :
    allocationNet market c d ≤ 2/3-c/2 := by
  rcases lt_or_eq_of_le hd.2.2 with hC | hC
  · obtain ⟨hb,_,hu⟩ := (feasible_iff _).1 hd
    rw [allocation_off_face hC c]
    exact (mul_le_mul_of_nonneg_left (by linarith [(hb 0).2] : (d 0+d 1)/2 ≤ 4/5)
      (by linarith [hc.2] : 0 ≤ 1-c)).trans (threshold hc.1)
  · rw [allocation_on_face hd hC c]
    exact (face_comparison hc.2 (hd.1 0).2).1

theorem optimum_value {c : ℝ} (hc : c ∈ Icc (4/9) (8/9)) : costValue market c = 2/3-c/2 := by
  have hc' : 0 ≤ c := by linarith [hc.1]
  obtain ⟨d,hd,he⟩ := (costValue_isGreatest market hc').1
  exact le_antisymm (he ▸ allocation_bound hc hd) ((high_net c).symm.le.trans (netProfit_le_costValue market hc' highOnly))

private theorem full_sale_implies_full_promotion (τ : Rule 2) (i : Fin 2) (hs : limitSales market τ i = 1) :
    (τ i:ℝ) = 1 := by
  have hr : (limitRates market τ).promoted ≤ 1 ∧ (limitRates market τ).competitive < 1 := by
    by_cases he : frequency τ = 0 ∨ frequency τ = 1
    · norm_num [limitRates,he]
    by_cases hl : promotedMean market τ < market.outside
    · norm_num [limitRates,he,hl]
    by_cases ho : promotedMean market τ = market.outside
    · norm_num [limitRates,he,hl,ho]
    by_cases hC : promotedMean market τ ≤ market.competitor
    · norm_num [limitRates,he,hl,ho,hC]
    have ht := lt_of_le_of_ne (frequency_nonneg τ) (fun h => he (.inl h.symm))
    have hu := lt_of_le_of_ne (frequency_le_one market τ) (fun h => he (.inr h))
    simpa [limitRates,he,hl,ho,hC] using (mixingRate_mem ht hu (lt_of_not_ge hC)).2
  apply le_antisymm (τ i).2.2
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_left hr.1 (τ i).2.1
  have h₂ := mul_lt_mul_of_pos_left hr.2 (sub_pos.mpr h)
  change (τ i:ℝ) * _ + (1-(τ i:ℝ))*_ = 1 at hs
  linarith

/-- At every cost in the closed interval, even its two endpoints, equality in
actual policy net profit forces the high-only rule. -/
theorem unique_optimizer {c : ℝ} (hc : c ∈ Icc (4/9) (8/9)) (τ : Rule 2)
    (hτ : netProfit market c τ = costValue market c) : τ = highOnly := by
  let d := limitSales market τ
  have hx := (limitSales_feasible_and_frequency market τ).1
  change d ∈ feasibleSales market at hx
  have hc' : 0 < c := by linarith [hc.1]
  have hv := optimum_value hc
  have hp : 0 < costValue market c := by rw [hv]; linarith [hc.2]
  obtain ⟨hO,he⟩ := optimal_rule_positive_surplus market hc'.le hp hτ
  change 0 < surplus market market.outside d at hO
  change allocationNet market c d = costValue market c at he
  have hC : surplus market market.competitor d = 0 := by
    apply le_antisymm hx.2.2
    by_contra! h
    rw [allocation_off_face h c,hv] at he
    rw [outside_surplus] at hO
    have hd : (d 0+d 1)/2 < 4/5 := by linarith [(hx.1 0).2]
    have hn := mul_lt_mul_of_pos_left hd (by linarith [hc.2] : 0 < 1-c)
    linarith [threshold hc.1]
  have h₀ : d 0 = 1 := (face_comparison hc.2 (hx.1 0).2).2 (by simpa only [allocation_on_face hx hC c,hv] using he)
  have h₁ : d 1 = 1/3 := by rw [competitor_surplus,h₀] at hC; linarith
  have hmin : minimumFrequency market d = 1/2 := by
    rw [minimumFrequency,ite_eq_right (not_lt.mpr hC.ge),faceFrequency,minSale_eq_low hx]
    norm_num [mean,Fin.sum_univ_two,h₀,h₁]
  have ft : frequency τ = 1/2 := by
    have eqn := hτ.trans he.symm
    change profit market d-c*frequency τ = profit market d-c*minimumFrequency market d at eqn
    rw [hmin] at eqn
    exact mul_left_cancel₀ hc'.ne' (sub_right_inj.mp eqn)
  have p₀ := full_sale_implies_full_promotion τ 0 h₀
  have p₁ : (τ 1:ℝ) = 0 := by rw [frequency_eq,p₀] at ft; linarith
  funext i
  fin_cases i <;> apply Subtype.ext
  · exact p₀
  · exact p₁

theorem full_costless_boundary : (![1,3/5] : Fin 2 → ℝ) ∈ feasibleSales market := by
  rw [feasible_iff]
  refine ⟨fun i => ?_,by norm_num,by norm_num⟩
  fin_cases i <;> norm_num

theorem boundary_net (c : ℝ) : allocationNet market c ![1,3/5] = (1-c)*(4/5) := by
  rw [allocation_off_face (by norm_num [competitor_surplus] : surplus market market.competitor ![1,3/5] < 0)]
  norm_num

theorem face_feasible {x : ℝ} (hx : x ∈ Icc 0 1) : (![x,x/3] : Fin 2 → ℝ) ∈ feasibleSales market := by
  rw [feasible_iff]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  refine ⟨fun i => ?_,le_rfl,by linarith [hx.1]⟩
  fin_cases i
  · exact hx
  · exact ⟨by change 0 ≤ x/3; linarith [hx.1],by change x/3 ≤ 1; linarith [hx.2]⟩

private theorem high_lt_value_below {c : ℝ} (hc : 0 ≤ c) (hl : c < 4/9) : netProfit market c highOnly < costValue market c := by
  have hb := allocationNet_le_costValue market hc full_costless_boundary
  rw [boundary_net] at hb
  rw [high_net]
  linarith

private theorem high_lt_value_above {c : ℝ} (hu : 8/9 < c) : netProfit market c highOnly < costValue market c := by
  let x := (max 0 (3-9*c/4)+1)/2
  have hmax : max 0 (3-9*c/4) < 1 := max_lt (by norm_num) (by linarith)
  have hxl : 0 < x := by dsimp [x]; linarith [le_max_left 0 (3-9*c/4)]
  have hxu : x < 1 := by dsimp [x]; linarith
  have hcut : 3-9*c/4 < x := by dsimp [x]; linarith [le_max_right 0 (3-9*c/4)]
  have hden : 0 < 2*(3-x) := by linarith
  have hf : 2/3 < (3*c)/(2*(3-x)) := by apply (lt_div_iff₀ hden).2; linarith
  have hd := mul_neg_of_pos_of_neg (sub_pos.mpr hxu) (sub_neg.mpr hf)
  rw [← face_difference c x hxu.le] at hd
  have hD := face_feasible ⟨hxl.le,hxu.le⟩
  have hC : surplus market market.competitor ![x,x/3] = 0 := by rw [competitor_surplus]; simp; ring
  have hb := allocationNet_le_costValue market (by linarith : 0 ≤ c) hD
  rw [allocation_on_face hD hC] at hb
  change 2*x/3-c*(x/(3-x)) ≤ _ at hb
  rw [high_net]
  exact (sub_neg.mp hd).trans_le hb

theorem optimal_iff {c : ℝ} (hc : 0 ≤ c) :
    netProfit market c highOnly = costValue market c ↔ c ∈ Icc (4/9) (8/9) := by
  constructor
  · intro he
    exact ⟨le_of_not_gt fun h => (high_lt_value_below hc h).ne he,
      le_of_not_gt fun h => (high_lt_value_above h).ne he⟩
  · intro hi
    rw [high_net,optimum_value hi]

end CQL.Prominence.CostExample
