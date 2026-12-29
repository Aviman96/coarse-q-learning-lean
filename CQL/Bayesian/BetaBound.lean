module

public import CQL.Bayesian.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# A uniform beta density lower bound

The exponent charged to the remaining mass may be any nonnegative
number at least b−1. The induction uses exactly the tail exponent.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open ProbabilityTheory MeasureTheory
open scoped ENNReal
variable {q r t a b d : ℝ}

def excess (a : ℝ) := max (a-1) 0

def factor (a b d : ℝ) :=
  (1/beta a b) * (1/8:ℝ) ^ excess a * (1/4:ℝ) ^ d

theorem excess_nonneg (a : ℝ) : 0 ≤ excess a := le_max_right _ _

theorem factor_pos (ha : 0 < a) (hb : 0 < b) (d : ℝ) : 0 < factor a b d := by
  have := beta_pos ha hb
  unfold factor
  positivity

theorem smaller_power {x y u v : ℝ} (hy : 0 < y) (h : y ≤ x) (hx : x ≤ 1)
    (hu : 0 ≤ u) (hv : v ≤ u) :
    y ^ u ≤ x ^ v :=
  (Real.rpow_le_rpow hy.le h hu).trans
    (Real.rpow_le_rpow_of_exponent_ge (hy.trans_le h) hx hv)

theorem beta_lower (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hd' : b-1 ≤ d)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : t ∈ window q r) :
    ENNReal.ofReal (factor a b d * r ^ excess a * residual q r ^ d) ≤ betaPDF a b t := by
  obtain ⟨hl,hu,_,_⟩ := head_estimates hq hq' hr hr' ht
  have hR := residual_pos hq' hr
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) hl
  have ht'' : t < 1 := by linarith
  have hp := smaller_power (by positivity) hl ht''.le (excess_nonneg a) (le_max_left (a-1) 0)
  have he := smaller_power (by positivity) hu (by linarith) hd hd'
  have hz := beta_pos ha hb
  rw [betaPDF_of_pos_lt_one ht' ht'']
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (1/beta a b) * (r/8) ^ excess a * (residual q r / 4) ^ d := by
      unfold factor
      rw [show r/8 = (1/8:ℝ)*r by ring, show residual q r/4 = (1/4:ℝ)*residual q r by ring,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/8) hr.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/4) hR.le]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) he
      (by positivity) (by positivity)

end CQL.Bayesian.Thickness
