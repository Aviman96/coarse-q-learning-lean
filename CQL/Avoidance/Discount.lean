module

public import CQL.Avoidance.Damping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Inverse Euler products and a gap-summation estimate

For each growing observation the complex inverse product is bounded
by the smaller real discount. Their ratio pays for the entire accumulated
error uniformly in the length of the window.
-/

@[expose] public section
noncomputable section
namespace CQL.Avoidance
open Set Filter
open scoped Topology

def inverseEuler (a : ℕ → ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => inverseEuler a z k / (1 + (a k : ℂ) * z)

variable {a : ℕ → ℝ} {c : ℝ} {z : ℂ}

theorem inverse_step (hz : 0 < z.re) (ha : ∀ k, 0 < a k) (k : ℕ) :
    inverseEuler a z (k+1) * (1 + (a k : ℂ)*z) = inverseEuler a z k := by
  have hp := (add_pos one_pos (mul_pos (ha k) hz)).trans_le (euler_growth z (a k))
  rw [inverseEuler,div_mul_cancel₀ _ (norm_pos_iff.mp hp)]

theorem inverse_expand (hz : 0 < z.re) (ha : ∀ k, 0 < a k) (k : ℕ) :
    ‖inverseEuler a z (k+1)‖ * (1 + a k * z.re) ≤ ‖inverseEuler a z k‖ := by
  refine (mul_le_mul_of_nonneg_left (euler_growth z (a k)) (norm_nonneg _)).trans_eq ?_
  rw [← norm_mul,inverse_step hz ha]

theorem inverse_block (hz : 0 < z.re) (ha : ∀ k, 0 < a k) (k : ℕ) :
    1 ≤ ‖inverseEuler a z k‖ * Real.exp ((∑ i ∈ Finset.range k, a i) * ‖z‖) := by
  induction k with
  | zero => simp [inverseEuler]
  | succ k ih =>
    rw [Finset.sum_range_succ,add_mul,Real.exp_add,mul_left_comm,← mul_assoc]
    have hb : ‖1 + (a k : ℂ)*z‖ ≤ Real.exp (a k * ‖z‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg (ha k).le,add_comm]
      exact Real.add_one_le_exp _
    have he := mul_le_mul_of_nonneg_left hb (norm_nonneg (inverseEuler a z (k+1)))
    rw [← norm_mul,inverse_step hz ha] at he
    exact ih.trans (by simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_right he (Real.exp_pos ((∑ i ∈ Finset.range k, a i)*‖z‖)).le)

def cost (a : ℕ → ℝ) (c : ℝ) (z : ℂ) (k : ℕ) :=
  a k * ‖inverseEuler a z (k+1)‖ / discount a c k

theorem cost_nonneg (hc : 0 < c) (ha : ∀ k, 0 < a k) (z : ℂ) (k : ℕ) :
    0 ≤ cost a c z k :=
  div_nonneg (mul_nonneg (ha k).le (norm_nonneg _)) (discount_pos hc ha k).le

theorem inverse_ratio_step (hc : 0 < c) (hz : c < z.re) (ha : ∀ k, 0 < a k) (k : ℕ) :
    ‖inverseEuler a z (k+1)‖ / discount a c (k+1) + (z.re-c) * cost a c z k ≤
      ‖inverseEuler a z k‖ / discount a c k := by
  have hd := discount_pos hc ha k
  unfold cost
  rw [discount,div_div_eq_mul_div,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by
    linarith only [inverse_expand (hc.trans hz) ha k]) hd.le

theorem inverse_ratio (hc : 0 < c) (hz : c < z.re) (ha : ∀ k, 0 < a k) (k : ℕ) :
    ‖inverseEuler a z k‖ / discount a c k +
      (z.re-c) * ∑ i ∈ Finset.range k, cost a c z i ≤ 1 := by
  induction k with
  | zero => simp [inverseEuler,discount]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih,inverse_ratio_step hc hz ha k]

theorem cost_sum (hc : 0 < c) (hz : c < z.re) (ha : ∀ k, 0 < a k) (k : ℕ) :
    ∑ i ∈ Finset.range k, cost a c z i ≤ 1 / (z.re-c) := by
  rw [le_div_iff₀ (sub_pos.mpr hz),mul_comm]
  exact (le_add_of_nonneg_left (div_nonneg (norm_nonneg _) (discount_pos hc ha k).le)).trans
    (inverse_ratio hc hz ha k)

theorem inverse_le (hc : 0 < c) (hz : c < z.re) (ha : ∀ k, 0 < a k) (k : ℕ) :
    ‖inverseEuler a z k‖ ≤ discount a c k := by
  have h := mul_nonneg (sub_pos.mpr hz).le
    (Finset.sum_nonneg (s := Finset.range k) (fun i _ => cost_nonneg hc ha z i))
  exact (div_le_one (discount_pos hc ha k)).mp
    ((le_add_of_nonneg_right h).trans (inverse_ratio hc hz ha k))

end CQL.Avoidance
