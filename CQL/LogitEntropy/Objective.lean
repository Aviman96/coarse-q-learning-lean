module

public import CQL.LogitEntropy.Simplex
import Mathlib.Tactic.Ring

/-! # Exact loss from any feasible choice -/

@[expose] public section
noncomputable section

namespace CQL.LogitEntropy

variable {S : Type*} [DecidableEq S] {w : Finset S} {p : S → ℝ}
  {β : Sensitivity} (v : Valuation S)

/-- Relative entropy from the uniform distribution, before scaling by 1/β. -/
def cost (w : Finset S) (p : S → ℝ) : ℝ :=
  ∑ s ∈ w, p s * Real.log (p s / (1 / (w.card : ℝ)))

/-- The objective at lines 1780–1786. Optimization is restricted to β > 0. -/
def net (β : Sensitivity) (v : Valuation S) (w : Finset S) (p : S → ℝ) : ℝ :=
  (∑ s ∈ w, p s * v s) - 1 / (β : ℝ) * cost w p

/-- The logarithm of the mean exponential score. -/
def potential (β : Sensitivity) (v : Valuation S) (w : Finset S) : ℝ :=
  Real.log (logitDenom β v w / (w.card : ℝ))

theorem cost_eq (v : Valuation S) (w : Finset S) (p : S → ℝ) :
    cost w p = relative w p (logit 0 v w) := by
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [logit_zero, ite_eq_left hs]

theorem cost_nonneg (hw : w.Nonempty) (hp : Row w p) :
    0 ≤ cost w p ∧ (cost w p = 0 ↔ p = logit 0 v w) := by
  rw [cost_eq v]
  exact gibbs hp (logit_row hw 0 v) (fun s hs => (logit_pos_iff 0 v w s).mpr hs)

/-- Zero weights require no logarithm identities at zero. -/
theorem coordinate (β : Sensitivity) {s : S} (hs : s ∈ w) (x : ℝ) :
    x * Real.log (x / logit β v w s) =
      x * Real.log (x / (1 / (w.card : ℝ))) -
        (β : ℝ) * (x * v s) + x * potential β v w := by
  by_cases hx : x = 0
  · simp [hx]
  have hw : w.Nonempty := ⟨s, hs⟩
  have hc : (w.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hw).ne'
  have hD := (denom_pos β v hw).ne'
  rw [Real.log_div hx ((logit_pos_iff β v w s).mpr hs).ne', logit_of_mem β v hs,
    Real.log_div (Real.exp_pos _).ne' hD, Real.log_exp,
    Real.log_div hx (one_div_ne_zero hc), Real.log_div one_ne_zero hc, Real.log_one,
    potential, Real.log_div hD hc]
  ring

theorem relative_expansion (β : Sensitivity) (hp : Row w p) :
    relative w p (logit β v w) =
      cost w p - (β : ℝ) * (∑ s ∈ w, p s * v s) + potential β v w := by
  calc
    _ = ∑ s ∈ w, (p s * Real.log (p s / (1 / (w.card : ℝ))) -
        (β : ℝ) * (p s * v s) + p s * potential β v w) :=
      Finset.sum_congr rfl fun s hs => coordinate v β hs (p s)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hp.2.2, one_mul]
      rfl

theorem objective_gap (hb : 0 < (β : ℝ)) (hp : Row w p) :
    potential β v w - (β : ℝ) * net β v w p = relative w p (logit β v w) := by
  rw [relative_expansion v β hp, net, mul_sub, ← mul_assoc, mul_one_div_cancel hb.ne', one_mul]
  ring

end CQL.LogitEntropy
