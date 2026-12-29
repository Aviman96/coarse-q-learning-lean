module

public import CQL.Equilibrium.BalancedBinary
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The binary cancellation

December 24, Appendix I, physical p. 148, lines 9435–9445. We sum ordered
edges twice and interchange the indices. This avoids imposing an order on
the class type.
-/

@[expose] public section
noncomputable section
namespace CQL

open Real BinaryConstantSum

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {c : ℝ}

/-- The printed centered reward row, computed from the actual tree. -/
theorem BinaryConstantSum.reward_row (h : BinaryConstantSum T c) (β : Sensitivity)
    (v : Valuation S) (s : S) :
    rewardMass T β v s - c * propensity T β v s =
      ∑ r, B T c s r * (exp (β * (v s - c)) /
        (exp (β * (v s - c)) + exp (β * (v r - c)))) := by
  rw [h.centered_reward]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hm : {s,r} ∈ T.support.menus
  · rw [← logit_add_const β v (-c), logit_of_mem _ _ (by simp : s ∈ ({s,r} : Finset S))]
    simp [logitDenom,h.distinct hm,sub_eq_add_neg]
  · simp [B,hm]

namespace Balanced

private theorem sinh_mul_exp (u : ℝ) : sinh u * exp u = (exp u ^ 2 - 1) / 2 := by
  rw [sinh_eq, div_mul_eq_mul_div, sub_mul, ← exp_add (-u) u, neg_add_cancel, exp_zero]
  ring

/-- Pair the two orientations before summing. -/
theorem sinh_pair (x y : ℝ) :
    sinh x * (exp x / (exp x + exp y)) - sinh y * (exp y / (exp y + exp x)) =
      (exp x - exp y) / 2 := by
  rw [add_comm (exp y), ← mul_div_assoc, ← mul_div_assoc, ← sub_div, sinh_mul_exp, sinh_mul_exp]
  apply (div_eq_iff (add_pos (exp_pos x) (exp_pos y)).ne').mpr
  ring

theorem column (h : Balanced T c) (r : S) : ∑ s, B T c s r = 0 := by
  simp_rw [fun s => h.skew r s]
  rw [Finset.sum_neg_distrib,h.row,neg_zero]

/-- Equation (I.1), at the original payoff midpoint and for every finite
sensitivity including zero. -/
theorem cancellation (h : Balanced T c) (β : Sensitivity) (v : Valuation S) :
    ∑ s, sinh (β * (v s - c)) * (rewardMass T β v s - c * propensity T β v s) = 0 := by
  let u := fun s => (β : ℝ) * (v s - c)
  let f := fun s r => sinh (u s) * (B T c s r * (exp (u s) / (exp (u s) + exp (u r))))
  have edge (s r : S) : f s r + f r s =
      B T c s r * exp (u s) / 2 - B T c s r * exp (u r) / 2 := by
    dsimp only [f]
    rw [h.skew s r]
    linear_combination B T c s r * sinh_pair (u s) (u r)
  have row : ∑ s, ∑ r, B T c s r * exp (u s) / 2 = 0 := by
    simp_rw [← Finset.sum_div, ← Finset.sum_mul, h.row]
    simp
  have col : ∑ s, ∑ r, B T c s r * exp (u r) / 2 = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div, ← Finset.sum_mul, h.column]
    simp
  have he : (∑ s, ∑ r, f s r) + (∑ r, ∑ s, f s r) = 0 := by
    simp_rw [← Finset.sum_add_distrib, edge, Finset.sum_sub_distrib]
    rw [row,col,sub_zero]
  rw [Finset.sum_comm (f := f)] at he
  simp_rw [h.reward_row β v, Finset.mul_sum]
  change ∑ s, ∑ r, f s r = 0
  rw [Finset.sum_comm]
  linarith

end Balanced
end CQL
