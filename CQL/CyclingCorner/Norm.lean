module

public import CQL.CyclingCorner.Gaps
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential bounds on the two logit targets and their joint operator norm -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal

theorem sigmoid_bound {δ q : ℝ} (β : Sensitivity) (hq : q ≤ -δ) :
    Real.sigmoid (β * q) ≤ Real.exp (-(β*δ)) := by
  have hb : (β:ℝ) * q ≤ -(β * δ) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left hq β.coe_nonneg
  apply (Real.sigmoid_le hb).trans
  rw [← Real.sigmoid_mul_rexp_neg]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.sigmoid_le_one _)

theorem Dominated.small {δ : ℝ} (hv : Dominated δ V) (β : Sensitivity) :
    ‖shares β V‖ ≤ Real.exp (-(β*δ)) := by
  have hp := shares_mem β V
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp.1.1,abs_of_pos hp.2.1]
  exact max_le (sigmoid_bound β hv.1) (sigmoid_bound β hv.2)

theorem one_row (β : Sensitivity) {x b : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hb : x ≤ b)
    (w : Valuation Classes) (i : Classes) :
    ‖x * (1-x) * (β * (w i - w 1))‖ ≤ 2 * β * b * ‖w‖ := by
  have hp : x * (1-x) ≤ b :=
    (mul_le_of_le_one_right hx.1.le (sub_le_self _ hx.1.le)).trans hb
  have hn : ‖w i - w 1‖ ≤ ‖w‖ + ‖w‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2)),
    norm_mul, Real.norm_eq_abs,abs_of_nonneg β.coe_nonneg]
  exact (mul_le_mul hp (mul_le_mul_of_nonneg_left hn β.coe_nonneg)
    (mul_nonneg β.coe_nonneg (norm_nonneg _)) (hx.1.le.trans hb)).trans_eq (by ring)

theorem Dominated.derivative {δ : ℝ} (hv : Dominated δ V) (β : Sensitivity) :
    ‖shareDerivative β (shares β V)‖ ≤ 2 * β * Real.exp (-(β*δ)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hp := shares_mem β V
  rw [Prod.norm_def]
  exact max_le (one_row β hp.1 (sigmoid_bound β hv.1) w 0)
    (one_row β hp.2 (sigmoid_bound β hv.2) w 2)

end Figure
end CQL.Cycling.Robust
