module

public import CQL.TransverseEscape.Products
public import CQL.TransverseEscape.Gain

/-!
# Bounds on the ordered products

December 24, Appendix A, lines 2628–2633 and 2656–2659.
The forward product is bounded on the doubled interval. A lower
expansion bound at every step forces the inverse product to vanish
on paths that never exit.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter MeasureTheory
open scoped Topology

variable {Ω U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {n k : ℕ} {B : ℕ → Ω → U →L[ℝ] U} {χ d K : ℝ}

theorem discount_contracts (hi : ∀ i ≥ n, ∀ x, ‖(B i x).inverse‖ ≤ 1) (k : ℕ) (x : Ω) :
    ‖discount n B k x‖ ≤ 1 := by
  induction k with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    by_cases hk : n ≤ k
    · rw [discount_step hk]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul ih (hi k hk x) (norm_nonneg _) zero_le_one).trans (one_mul _).le)
    · rw [discount_start (by omega)]
      exact ContinuousLinearMap.norm_id_le

theorem forward_product (hχ : 0 < χ) (hK : 0 ≤ K)
    (hu : ∀ i ≥ n, ∀ x, ‖B i x‖ ≤ 1 + K * gain χ i) (hk : n ≤ k) (x : Ω) :
    ‖forward n B k x‖ ≤ ∏ i ∈ Finset.Ico n k, (1 + K * gain χ i) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [forward_start le_rfl, Finset.Ico_self, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | succ k hk ih =>
    rw [forward_step hk, Finset.prod_Ico_succ_top hk, mul_comm]
    have := gain_pos hχ k
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hu k hk x) ih (norm_nonneg _) (by positivity))

theorem forward_window (hχ : 0 < χ) (hK : 0 ≤ K)
    (hu : ∀ i ≥ n, ∀ x, ‖B i x‖ ≤ 1 + K * gain χ i) (hn : 1 ≤ n) (hk : n ≤ k)
    (h₂ : k ≤ 2*n) (x : Ω) :
    ‖forward n B k x‖ ≤ Real.exp K := by
  refine (forward_product hχ hK hu hk x).trans ?_
  refine (Real.prod_one_add_le_exp_sum _ (f := fun i => K * gain χ i)
    (fun i => mul_nonneg hK (gain_pos hχ i).le)).trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right hK (gain_window hχ hn h₂)

theorem discount_product {x : Ω}
    (hi : ∀ i ≥ n, ‖(B i x).inverse‖ ≤ (1+d*gain χ i)⁻¹) (hk : n ≤ k) :
    ‖discount n B k x‖ ≤ ∏ i ∈ Finset.Ico n k, (1+d*gain χ i)⁻¹ := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [discount_start le_rfl, Finset.Ico_self, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | succ k hk ih =>
    rw [discount_step hk, Finset.prod_Ico_succ_top hk]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih (hi k hk) (norm_nonneg _) ((norm_nonneg _).trans ih))

theorem geometric_lower (hχ : 0 < χ) (hd : 0 < d) (hk : n ≤ k) :
    1 + d * ∑ i ∈ Finset.Ico n k, gain χ i ≤ ∏ i ∈ Finset.Ico n k, (1 + d * gain χ i) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, Finset.prod_Ico_succ_top hk]
    have h := gain_pos hχ k
    have hu := Finset.sum_nonneg (s := Finset.Ico n k) (fun i _ => (gain_pos hχ i).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih
      (show 0 ≤ 1+d*gain χ k by positivity))
    linarith only [mul_nonneg (mul_nonneg hd.le hu) (mul_nonneg hd.le h.le)]

theorem discount_vanishes (hχ : 0 < χ) (hd : 0 < d) {x : Ω}
    (hi : ∀ i ≥ n, ‖(B i x).inverse‖ ≤ (1+d*gain χ i)⁻¹) :
    Tendsto (fun k => ‖discount n B k x‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => 1+d*∑ i ∈ Finset.Ico n k, gain χ i) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_left zero_le_one)
      ((gain_diverges hχ n).const_mul_atTop hd)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp ht)
  filter_upwards [eventually_ge_atTop n] with k hk
  have hu := Finset.sum_nonneg (s := Finset.Ico n k) (fun i _ => (gain_pos hχ i).le)
  refine (discount_product hi hk).trans ?_
  rw [Finset.prod_inv_distrib, Function.comp_apply]
  exact inv_anti₀ (by positivity) (geometric_lower hχ hd hk)

end CQL.TransverseEscape
