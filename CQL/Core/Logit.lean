module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.NNReal.Basic

/-! The finite-menu logit rule from Appendix B, equation (B.1). -/

@[expose] public section

noncomputable section

open scoped BigOperators NNReal

namespace CQL

variable {S : Type*}

/-- Sum of logit scores in an arbitrary finite menu. -/
def logitDenom (β : ℝ≥0) (v : S → ℝ) (ω : Finset S) : ℝ :=
  ∑ r ∈ ω, Real.exp (β * v r)

theorem denom_pos (β : ℝ≥0) (v : S → ℝ) {ω : Finset S} (hω : ω.Nonempty) :
    0 < logitDenom β v ω :=
  Finset.sum_pos (fun r _ => Real.exp_pos (β * v r)) hω

variable [DecidableEq S]

/-- Class choice on a finite menu, extended by zero to unavailable classes. -/
def logit (β : ℝ≥0) (v : S → ℝ) (ω : Finset S) (s : S) : ℝ :=
  if s ∈ ω then Real.exp (β * v s) / logitDenom β v ω else 0

theorem logit_of_mem (β : ℝ≥0) (v : S → ℝ) {ω : Finset S} {s : S} (hs : s ∈ ω) :
    logit β v ω s = Real.exp (β * v s) / logitDenom β v ω :=
  ite_eq_left hs

@[simp] theorem logit_of_notMem (β : ℝ≥0) (v : S → ℝ) {ω : Finset S} {s : S} (hs : s ∉ ω) :
    logit β v ω s = 0 :=
  ite_eq_right hs

@[simp] theorem logit_pos_iff (β : ℝ≥0) (v : S → ℝ) (ω : Finset S) (s : S) :
    0 < logit β v ω s ↔ s ∈ ω := by
  by_cases hs : s ∈ ω
  · rw [iff_true_intro hs, iff_true, logit_of_mem β v hs]
    exact div_pos (Real.exp_pos _) (denom_pos β v ⟨s, hs⟩)
  · simp [hs]

theorem logit_nonneg (β : ℝ≥0) (v : S → ℝ) (ω : Finset S) (s : S) :
    0 ≤ logit β v ω s := by
  by_cases hs : s ∈ ω
  · exact ((logit_pos_iff β v ω s).2 hs).le
  · simp [hs]

theorem sum_logit (β : ℝ≥0) (v : S → ℝ) {ω : Finset S} (hω : ω.Nonempty) :
    ∑ s ∈ ω, logit β v ω s = 1 := by
  calc
    ∑ s ∈ ω, logit β v ω s = ∑ s ∈ ω, Real.exp (β * v s) / logitDenom β v ω :=
      Finset.sum_congr rfl fun s hs => logit_of_mem β v hs
    _ = 1 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      exact mul_inv_cancel₀ (denom_pos β v hω).ne'

theorem sum_logit_univ [Fintype S] (β : ℝ≥0) (v : S → ℝ) {ω : Finset S}
    (hω : ω.Nonempty) : ∑ s, logit β v ω s = 1 := by
  rw [← sum_logit β v hω]
  exact (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => logit_of_notMem β v hs).symm

theorem logit_le_one (β : ℝ≥0) (v : S → ℝ) (ω : Finset S) (s : S) :
    logit β v ω s ≤ 1 := by
  by_cases hs : s ∈ ω
  · rw [← sum_logit β v ⟨s, hs⟩]
    exact Finset.single_le_sum (fun r _ => logit_nonneg β v ω r) hs
  · simp [hs]

@[simp] theorem logit_singleton (β : ℝ≥0) (v : S → ℝ) (a s : S) :
    logit β v {a} s = if s = a then 1 else 0 := by
  by_cases hs : s = a
  · subst s
    simp [logit, logitDenom, (Real.exp_pos _).ne']
  · simp [logit, hs]

@[simp] theorem logit_zero (v : S → ℝ) (ω : Finset S) (s : S) :
    logit 0 v ω s = if s ∈ ω then 1 / (ω.card : ℝ) else 0 := by
  simp [logit, logitDenom]

theorem logit_add_const (β : ℝ≥0) (v : S → ℝ) (c : ℝ) (ω : Finset S) (s : S) :
    logit β (fun r => v r + c) ω s = logit β v ω s := by
  by_cases hs : s ∈ ω
  · simp only [logit_of_mem _ _ hs, logitDenom, mul_add, Real.exp_add, ← Finset.sum_mul]
    exact mul_div_mul_right _ _ (Real.exp_pos _).ne'
  · simp [hs]

end CQL
