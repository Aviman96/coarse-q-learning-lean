module

public import CQL.Bayesian.BetaBound
public import CQL.Bayesian.Dirichlet
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cancellation of the residual mass

The exponent on the tail is its dimension plus its positive shape
excesses. This dominates the exponent of the head's residual factor.
The rescaled radius then cancels that factor exactly.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
variable {Y : Type*} {a : Y → ℝ} {s : Finset Y} {i : Y}

def degree (a : Y → ℝ) (s : Finset Y) :=
  (s.card : ℝ) - 1 + ∑ j ∈ s, excess (a j)

theorem degree_nonneg (a : Y → ℝ) (hs : s.Nonempty) : 0 ≤ degree a s := by
  have hc : (1:ℝ) ≤ s.card := by exact_mod_cast Finset.one_le_card.mpr hs
  exact add_nonneg (sub_nonneg.mpr hc) (Finset.sum_nonneg fun _ _ => excess_nonneg _)

theorem degree_bound (a : Y → ℝ) (s : Finset Y) : massOn a s - 1 ≤ degree a s := by
  have hh : ∑ j ∈ s, (a j - 1) ≤ ∑ j ∈ s, excess (a j) :=
    Finset.sum_le_sum fun _ _ => le_max_left _ _
  rw [Finset.sum_sub_distrib] at hh
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hh
  unfold degree massOn
  linarith

theorem degree_insert [DecidableEq Y] (a : Y → ℝ) (hi : i ∉ s) :
    degree a (insert i s) = excess (a i) + degree a s + 1 := by
  rw [degree,Finset.card_insert_of_notMem hi, Finset.sum_insert hi, degree]
  push_cast
  ring

theorem cancel_residual {q r : ℝ} (hq : q ≤ 1) (hr : 0 < r)
    (u d B C : ℝ) :
    B * ((1/4:ℝ) ^ d) * C / 4 * r ^ (u+d+1) =
      (B * r ^ u * residual q r ^ d * (r/4)) * (C * radius q r ^ d) := by
  have hR := residual_pos hq hr
  have hh : residual q r * radius q r = (1/4:ℝ)*r := by
    linarith [radius_cost hq hr]
  have hv := congrArg (fun x : ℝ => x ^ d) hh
  simp only [Real.mul_rpow hR.le (radius_pos hq hr).le,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) hr.le] at hv
  rw [Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one]
  linear_combination -(B*C*r^u*r/4) * hv

end CQL.Bayesian.Thickness
