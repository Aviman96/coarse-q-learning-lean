module

public import CQL.Examples.BalancedGap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An exact scaled exponential quotient

Appendix I, lines 9497–9536. The third-order remainder is continuous at
zero by the fourth-order estimate for the exponential series.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample
open Real Filter
open scoped Topology

def remainder (t : ℝ) : ℝ :=
  if t = 0 then 1/6 else (exp t - 1 - t - t^2/2) / t^3

@[simp] theorem remainder_zero : remainder 0 = 1/6 := ite_eq_left rfl

theorem remainder_bound {t : ℝ} (ht : |t| ≤ 1) : |remainder t - 1/6| ≤ |t| := by
  by_cases hn : t = 0
  · simp [hn]
  have hb := Real.exp_bound ht (n := 4) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hb
  have he : remainder t - 1/6 =
      (exp t - (1 + t + t^2/2 + t^3/6)) / t^3 := by
    rw [remainder,ite_eq_right hn]
    field_simp
    ring
  rw [he,abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr hn) 3)]
  nlinarith [show 0 ≤ |t|^4 by positivity]

theorem remainder_continuous : ContinuousAt remainder 0 := by
  rw [Metric.continuousAt_iff]
  intro ε he
  refine ⟨min ε 1,lt_min he zero_lt_one,?_⟩
  intro t ht
  rw [dist_zero_right,Real.norm_eq_abs,lt_min_iff] at ht
  rw [remainder_zero,Real.dist_eq]
  exact (remainder_bound ht.2.le).trans_lt ht.1

def quotient (s x : ℝ) : ℝ := x + s*(x^2/2) + s^2*(x^3*remainder (s*x))

@[simp] theorem quotient_zero (x : ℝ) : quotient 0 x = x := by simp [quotient]

theorem quotient_exp (s x : ℝ) : 1 + s*quotient s x = exp (s*x) := by
  by_cases h : s*x = 0
  · rcases mul_eq_zero.mp h with hs|hx
    · simp [hs]
    · simp [hx,quotient]
  unfold quotient
  rw [remainder,ite_eq_right h]
  obtain ⟨hs,hx⟩ := mul_ne_zero_iff.mp h
  field_simp
  ring

theorem quotient_of_ne {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    quotient s x = (exp (s*x)-1)/s := by
  rw [eq_div_iff hs]
  linarith [quotient_exp s x]

theorem quotient_continuous (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => quotient p.2 p.1) (x,0) := by
  have hr : ContinuousAt (fun p : ℝ × ℝ => remainder (p.2*p.1)) (x,0) :=
    ContinuousAt.comp (f := fun p : ℝ × ℝ => p.2*p.1)
      (g := remainder) (x := (x,0)) (by simpa using remainder_continuous) (by fun_prop)
  unfold quotient
  fun_prop

end CQL.Examples.BalancedExample
