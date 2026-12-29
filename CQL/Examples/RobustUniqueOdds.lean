module

public import CQL.Examples.RobustTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact logit estimates for the three-menu model

December 24, E.2, proof steps 2 and 3. The same odds identity regularizes
B at the singular corner and controls the inverse logit on an interior
interval. The estimates concern the actual two binary logit shares.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL.Cycling.Robust

/-- Cross-multiplied odds. No ratio of vanishing probabilities appears. -/
theorem sigmoid_odds (x y : ℝ) :
    Real.sigmoid y * Real.exp (x - y) * (1 - Real.sigmoid x) =
      Real.sigmoid x * (1 - Real.sigmoid y) := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
    ← Real.sigmoid_mul_rexp_neg y]
  rw [show x - y = x + -y by ring, Real.exp_add, Real.exp_neg x]
  have hx := (Real.exp_pos x).ne'
  field_simp

private theorem sigmoid_gap_le {x y : ℝ} (h : y ≤ x)
    (hy : 1 / 4 < Real.sigmoid y) (hx : Real.sigmoid x < 3 / 4) :
    x - y ≤ 16 * |Real.sigmoid x - Real.sigmoid y| := by
  have hc : 1 / 16 ≤ Real.sigmoid y * (1 - Real.sigmoid x) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hx.le)]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x - y))
    (mul_nonneg (Real.sigmoid_nonneg y) (sub_nonneg.mpr (Real.sigmoid_le_one x)))
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h), he, sigmoid_odds x y,
    le_abs_self (Real.sigmoid x - Real.sigmoid y)]

/-- A fixed Lipschitz bound on the inverse of the binary logit. -/
theorem sigmoid_gap_bound {x y : ℝ}
    (hx : Real.sigmoid x ∈ Ioo (1 / 4) (3 / 4))
    (hy : Real.sigmoid y ∈ Ioo (1 / 4) (3 / 4)) :
    |x - y| ≤ 16 * |Real.sigmoid x - Real.sigmoid y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact sigmoid_gap_le h hy.1 hx.2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact sigmoid_gap_le h hx.1 hy.2

namespace Θ

variable (θ : Θ) {β : Sensitivity} {p : ℝ × ℝ}

/-- The equilibrium share equations after recovering the valuation vector. -/
theorem share_eq (hp : θ.field β p = 0) :
    Real.sigmoid (β * (θ.u - θ.B p.1 p.2)) = p.1 ∧
    Real.sigmoid (β * (θ.C p.2 - θ.B p.1 p.2)) = p.2 := by
  have he := (θ.field_eq_zero_iff β p).mp hp
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

theorem mem_of_field_zero (hp : θ.field β p = 0) : p ∈ Square := by
  rw [← (θ.field_eq_zero_iff β p).mp hp]
  exact shares_mem _ _

/-- At equilibrium, multiplying both B weights by q/(1−q) and
using the odds identity avoids the singularity as (q,r) approaches (1,1). -/
theorem B_eq_odds (hp : θ.field β p = 0) :
    θ.B p.1 p.2 =
      (θ.v * (θ.a * p.1) +
        θ.w * (θ.b * p.2 * Real.exp (β * (θ.u - θ.C p.2)))) /
      (θ.a * p.1 + θ.b * p.2 * Real.exp (β * (θ.u - θ.C p.2))) := by
  have hm := θ.mem_of_field_zero hp
  obtain ⟨hq, hr⟩ := θ.share_eq hp
  have ho := sigmoid_odds (β * (θ.u - θ.B p.1 p.2)) (β * (θ.C p.2 - θ.B p.1 p.2))
  rw [hq, hr, show (β : ℝ) * (θ.u - θ.B p.1 p.2) - β * (θ.C p.2 - θ.B p.1 p.2) =
    β * (θ.u - θ.C p.2) by ring] at ho
  have hd := add_pos (θ.X_pos hm.1.2) (θ.Y_pos hm.2.2)
  have he := add_pos (mul_pos θ.a_pos hm.1.1)
    (mul_pos (mul_pos θ.b_pos hm.2.1) (Real.exp_pos (β * (θ.u - θ.C p.2))))
  rw [B, div_eq_div_iff hd.ne' he.ne']
  unfold X Y
  linear_combination θ.a * θ.b * (θ.v - θ.w) * ho

end Θ

end CQL.Cycling.Robust
