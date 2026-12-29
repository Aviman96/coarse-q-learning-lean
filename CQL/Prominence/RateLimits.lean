module

public import CQL.Prominence.ValuationLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logit gaps and the two boundary cases of Lemma G.2

Appendix G, (G.7)–(G.9), lines 4493–4571, PDF pp. 106–107.
At the outside tie the valuation error is exponentially small. At the
competitor tie the equilibrium reward balance determines the purchase ratio.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ}

theorem promotedRate_eq_inv (M : Market J) (β : Sensitivity) (x : ℝ) :
    promotedRate M β x = 1 / (1 + expValue β (M.outside - x)) := by
  rw [expValue_sub, promotedRate]
  field_simp [(expValue_pos β x).ne', (add_pos (expValue_pos β x) (expValue_pos β M.outside)).ne']

theorem promotedRate_tendsto_one {M : Market J} {v : Sensitivity → ℝ} {a : ℝ}
    (hv : Tendsto v atTop (𝓝 a)) (ha : M.outside < a) :
    Tendsto (fun β => promotedRate M β (v β)) atTop (𝓝 1) := by
  simp_rw [promotedRate_eq_inv]
  have he := expValue_tendsto_zero_of_tendsto (hv.const_sub M.outside) (sub_neg.mpr ha)
  convert (tendsto_const_nhds (x := (1 : ℝ))).div (he.const_add 1) (by norm_num) using 1
  norm_num

theorem promotedRate_tendsto_zero {M : Market J} {v : Sensitivity → ℝ} {a : ℝ}
    (hv : Tendsto v atTop (𝓝 a)) (ha : a < M.outside) :
    Tendsto (fun β => promotedRate M β (v β)) atTop (𝓝 0) := by
  apply squeeze_zero (fun β => (promotedRate_pos M β _).le) _
    (expValue_tendsto_zero_of_tendsto (hv.sub_const M.outside) (sub_neg.mpr ha))
  intro β
  rw [expValue_sub]
  exact div_le_div_of_nonneg_left (expValue_pos β _).le (expValue_pos β _)
    (le_add_of_nonneg_left (expValue_pos β _).le)

theorem competitiveRate_tendsto_zero {M : Market J} {v : Sensitivity → ℝ} {a : ℝ}
    (hv : Tendsto v atTop (𝓝 a)) (ha : a < M.competitor) :
    Tendsto (fun β => competitiveRate M β (v β)) atTop (𝓝 0) := by
  apply squeeze_zero (fun β => (competitiveRate_pos M β _).le) _
    (expValue_tendsto_zero_of_tendsto (hv.sub_const M.competitor) (sub_neg.mpr ha))
  intro β
  rw [expValue_sub]
  exact div_le_div_of_nonneg_left (expValue_pos β _).le (expValue_pos β _)
    (le_add_of_nonneg_left (add_pos (expValue_pos β _) (expValue_pos β _)).le)

theorem full_outside_tendsto_zero (M : Market J) (v : Sensitivity → ℝ) :
    Tendsto (fun β => expValue β M.outside / fullDenom M β (v β)) atTop (𝓝 0) := by
  apply squeeze_zero (fun β => (div_pos (expValue_pos β _) (fullDenom_pos M β _)).le) _
    (expValue_tendsto_zero (sub_neg.mpr M.outside_lt_competitor))
  intro β
  rw [expValue_sub]
  exact div_le_div_of_nonneg_left (expValue_pos β _).le (expValue_pos β _)
    (le_add_of_nonneg_left (add_pos (expValue_pos β _) (expValue_pos β _)).le)

theorem ratio_le_of_le_outside (M : Market J) (β : Sensitivity) {x : ℝ} (hx : x ≤ M.outside) :
    ratio M β x ≤ 2 * expValue β (M.outside - M.competitor) := by
  rw [ratio_eq, expValue_sub]
  have he : expValue β x ≤ expValue β M.outside :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx β.coe_nonneg)
  calc
    _ ≤ (expValue β x + expValue β M.outside) / expValue β M.competitor :=
      div_le_div_of_nonneg_left (add_pos (expValue_pos β _) (expValue_pos β _)).le (expValue_pos β _)
        (le_add_of_nonneg_left (add_pos (expValue_pos β _) (expValue_pos β _)).le)
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right (expValue_pos β _)]
      linarith

variable {M : Market J} {τ : Rule J} {v : Sensitivity → ℝ}

theorem competitiveMean_lt_mean (hT : 0 < frequency τ) (hT' : frequency τ < 1)
    (ha : mean M.product < promotedMean M τ) : competitiveMean M τ < mean M.product := by
  have he : (1 - frequency τ) * (mean M.product - competitiveMean M τ) =
      frequency τ * (promotedMean M τ - mean M.product) := by
    linarith only [promoted_moment M τ hT, competitive_moment M τ hT']
  exact sub_pos.mp (pos_of_mul_pos_right (he ▸ mul_pos hT (sub_pos.mpr ha)) (sub_pos.mpr hT').le)

theorem IsBranch.balance (hv : IsBranch M τ v) (hT : 0 < frequency τ) (hT' : frequency τ < 1)
    (β : Sensitivity) :
    v β * (frequency τ + (1 - frequency τ) * ratio M β (v β)) =
      frequency τ * promotedMean M τ + (1 - frequency τ) * competitiveMean M τ * ratio M β (v β) :=
  (eq_div_iff (add_pos_of_pos_of_nonneg hT
    (mul_nonneg (sub_pos.mpr hT').le (ratio_mem M β _).1.le)).ne').mp
    ((hv β).trans (target_weighted M τ β hT hT' _))

theorem IsBranch.bounds_of_mean_le (hv : IsBranch M τ v) (hT : 0 < frequency τ)
    (ha : mean M.product ≤ promotedMean M τ) (β : Sensitivity) :
    mean M.product ≤ v β ∧ v β ≤ promotedMean M τ := by
  have h := target_bounds M τ β hT (v β)
  rwa [min_eq_right ha, max_eq_left ha, ← hv β] at h

theorem IsBranch.ratio_eq (hv : IsBranch M τ v) (hT : 0 < frequency τ) (hT' : frequency τ < 1)
    (ha : M.outside ≤ promotedMean M τ) (β : Sensitivity) :
    competitiveMean M τ < v β ∧ ratio M β (v β) =
      frequency τ * (promotedMean M τ - v β) / ((1 - frequency τ) * (v β - competitiveMean M τ)) := by
  have hm := M.mean_lt_outside.trans_le ha
  have hb := (competitiveMean_lt_mean hT hT' hm).trans_le ((hv.bounds_of_mean_le hT hm.le β).1)
  refine ⟨hb, (eq_div_iff (mul_pos (sub_pos.mpr hT') (sub_pos.mpr hb)).ne').mpr ?_⟩
  linarith only [hv.balance hT hT' β]

theorem IsBranch.outside_gap (hv : IsBranch M τ v) (hT : 0 < frequency τ) (hT' : frequency τ < 1)
    (ha : promotedMean M τ = M.outside) (β : Sensitivity) :
    0 ≤ promotedMean M τ - v β ∧ promotedMean M τ - v β ≤
      2 * (1-frequency τ) * (promotedMean M τ - competitiveMean M τ) / frequency τ *
        Real.exp (-(β : ℝ) * (M.competitor - M.outside)) := by
  let a := promotedMean M τ
  let b := competitiveMean M τ
  let T := frequency τ
  let r := ratio M β (v β)
  let e := expValue β (M.outside - M.competitor)
  have he : Real.exp (-(β : ℝ) * (M.competitor - M.outside)) = e := by
    unfold e expValue
    congr 1
    ring
  have hm : mean M.product < a := M.mean_lt_outside.trans_eq ha.symm
  have hba := (competitiveMean_lt_mean hT hT' hm).trans hm
  have hgap := sub_nonneg.mpr (hv.bounds_of_mean_le hT hm.le β).2
  have hR : r ≤ 2 * e := ratio_le_of_le_outside M β ((hv.bounds_of_mean_le hT hm.le β).2.trans_eq ha)
  have hbal := hv.balance hT hT' β
  change v β * (T + (1-T)*r) = T*a + (1-T)*b*r at hbal
  rw [he]
  refine ⟨hgap, ?_⟩
  change a - v β ≤ 2*(1-T)*(a-b)/T*e
  rw [div_mul_eq_mul_div, le_div_iff₀ hT]
  have h1 := mul_nonneg hgap (mul_nonneg (sub_pos.mpr hT').le (ratio_mem M β (v β)).1.le)
  have h2 := mul_le_mul_of_nonneg_left hR (mul_nonneg (sub_pos.mpr hT').le (sub_pos.mpr hba).le)
  change 0 ≤ (a-v β)*((1-T)*r) at h1
  change (1-T)*(a-b)*r ≤ (1-T)*(a-b)*(2*e) at h2
  linarith only [h1, h2, hbal]

theorem scaled_exp_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun β : Sensitivity => (β : ℝ) * Real.exp (-(β : ℝ) * c)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (sensitivity_tendsto.atTop_mul_const hc)).div_const c
  simp only [zero_div] at h
  apply h.congr
  intro β
  simp only [Function.comp_apply, pow_one]
  rw [neg_mul]
  field_simp

theorem IsBranch.outside_scaled (hv : IsBranch M τ v) (hT : 0 < frequency τ) (hT' : frequency τ < 1)
    (ha : promotedMean M τ = M.outside) :
    Tendsto (fun β : Sensitivity => (β : ℝ) * (v β - M.outside)) atTop (𝓝 0) := by
  let K := 2*(1-frequency τ)*(promotedMean M τ - competitiveMean M τ)/frequency τ
  have hz : Tendsto (fun β : Sensitivity => (β : ℝ) * (M.outside - v β)) atTop (𝓝 0) := by
    apply squeeze_zero (fun β => mul_nonneg β.coe_nonneg (ha ▸ (hv.outside_gap hT hT' ha β).1))
      (g := fun β : Sensitivity => K * ((β : ℝ) * Real.exp (-(β : ℝ) * (M.competitor-M.outside))))
    · intro β
      have hh := mul_le_mul_of_nonneg_left (hv.outside_gap hT hT' ha β).2 β.coe_nonneg
      change (β : ℝ) * (promotedMean M τ - v β) ≤ (β : ℝ) * (K * _) at hh
      calc
        _ = (β : ℝ) * (promotedMean M τ - v β) := by rw [ha]
        _ ≤ _ := hh
        _ = _ := by ring
    · simpa only [mul_zero] using (scaled_exp_tendsto_zero (sub_pos.mpr M.outside_lt_competitor)).const_mul K
  convert hz.neg using 1
  · funext β
    ring
  · simp

theorem IsBranch.promoted_tendsto_half (hv : IsBranch M τ v) (hT : 0 < frequency τ)
    (hT' : frequency τ < 1) (ha : promotedMean M τ = M.outside) :
    Tendsto (fun β => promotedRate M β (v β)) atTop (𝓝 (1/2)) := by
  have hg := (hv.outside_scaled hT hT' ha).neg
  have he : Tendsto (fun β => expValue β (M.outside - v β)) atTop (𝓝 1) := by
    convert Real.continuous_exp.continuousAt.tendsto.comp hg using 1
    · funext β
      change Real.exp _ = Real.exp _
      congr 1
      ring
    · simp
  simp_rw [promotedRate_eq_inv]
  convert (tendsto_const_nhds (x := (1 : ℝ))).div (he.const_add 1) (by norm_num) using 1
  norm_num

def mixingRate (M : Market J) (τ : Rule J) : ℝ := frequency τ * (promotedMean M τ - M.competitor) /
    ((1 - frequency τ) * (M.competitor - competitiveMean M τ))

theorem IsBranch.ratio_tendsto (hv : IsBranch M τ v) (hT : 0 < frequency τ)
    (hT' : frequency τ < 1) (ha : M.competitor ≤ promotedMean M τ) :
    Tendsto (fun β => ratio M β (v β)) atTop (𝓝 (mixingRate M τ)) := by
  have hO := M.outside_lt_competitor.le.trans ha
  have hC := hv.valuation_tendsto hT
  rw [min_eq_right ha] at hC
  have hb := (competitiveMean_lt_mean hT hT' (M.mean_lt_outside.trans_le hO)).trans
    (M.mean_lt_outside.trans M.outside_lt_competitor)
  simp_rw [fun β => (hv.ratio_eq hT hT' hO β).2]
  exact ((hC.const_sub _).const_mul _).div ((hC.sub_const _).const_mul _)
    (mul_pos (sub_pos.mpr hT') (sub_pos.mpr hb)).ne'

theorem mixingRate_mem (hT : 0 < frequency τ) (hT' : frequency τ < 1)
    (ha : M.competitor < promotedMean M τ) : mixingRate M τ ∈ Set.Ioo 0 1 := by
  have hm := M.mean_lt_outside.trans M.outside_lt_competitor
  have hb := (competitiveMean_lt_mean hT hT' (hm.trans ha)).trans hm
  have hd := mul_pos (sub_pos.mpr hT') (sub_pos.mpr hb)
  refine ⟨div_pos (mul_pos hT (sub_pos.mpr ha)) hd, (div_lt_one hd).2 ?_⟩
  linarith only [hm, promoted_moment M τ hT, competitive_moment M τ hT']

theorem mixingRate_eq_sums (hT : 0 < frequency τ) (hT' : frequency τ < 1) :
    mixingRate M τ = (∑ i, (τ i : ℝ) * (M.product i - M.competitor)) /
      (∑ i, (1 - (τ i : ℝ)) * (M.competitor - M.product i)) := by
  have hn : mean (fun i => (τ i : ℝ)*(M.product i-M.competitor)) =
      frequency τ * (promotedMean M τ - M.competitor) := by
    simp_rw [mul_sub]
    rw [mean_sub, mean_mul_const, promoted_moment M τ hT]
    rfl
  have hd : mean (fun i => (1-(τ i : ℝ))*(M.competitor-M.product i)) =
      (1-frequency τ) * (M.competitor-competitiveMean M τ) := by
    simp_rw [mul_sub]
    rw [mean_sub, mean_mul_const, mean_complement M, mean_product_complement, competitive_moment M τ hT']
  rw [mixingRate, ← hn, ← hd, mean, mean]
  exact div_div_div_cancel_right₀ M.card_pos.ne' _ _

end CQL.Prominence
