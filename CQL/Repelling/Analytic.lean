module

public import CQL.Repelling.Removable
public import CQL.Examples.BalancedRatio
import Mathlib.Tactic.Positivity

/-! # Joint analyticity of the divided exponential ratios -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {s x y : E → ℝ}

theorem analytic_ratio (u v c d k : ℝ)
    (hs : AnalyticAt ℝ s p) (hx : AnalyticAt ℝ x p) (hy : AnalyticAt ℝ y p)
    (hn : den c d k (s p) (x p) (y p) ≠ 0) :
    AnalyticAt ℝ (fun t => ratio u v c d k (s t) (x t) (y t)) p := by
  have ha := analytic_quotient hs hx
  have hb := analytic_quotient hs hy
  unfold ratio
  refine AnalyticAt.fun_div ?_ ?_ ?_
  · exact (analyticAt_const.fun_mul ha).fun_add (analyticAt_const.fun_mul hb)
  · unfold den
    fun_prop
  · exact hn

theorem analytic_tail (u v : ℝ)
    (hs : AnalyticAt ℝ s p) (hx : AnalyticAt ℝ x p) (hy : AnalyticAt ℝ y p) :
    AnalyticAt ℝ (fun t => tailTerm u v (s t) (x t) (y t)) p := by
  have ha := (analytic_remainder (s p * x p)).comp_of_eq (hs.fun_mul hx) rfl
  have hb := (analytic_remainder (s p * y p)).comp_of_eq (hs.fun_mul hy) rfl
  exact ((analyticAt_const.fun_mul (hx.fun_pow 3)).fun_mul ha).fun_add
    ((analyticAt_const.fun_mul (hy.fun_pow 3)).fun_mul hb)

theorem analytic_last (u v c d k : ℝ)
    (hs : AnalyticAt ℝ s p) (hx : AnalyticAt ℝ x p) (hy : AnalyticAt ℝ y p)
    (hn : den c d k (s p) (x p) (y p) ≠ 0) :
    AnalyticAt ℝ (fun t => lastTerm u v c d k (s t) (x t) (y t)) p := by
  have ha := analytic_quotient hs hx
  have hb := analytic_quotient hs hy
  have hu := analytic_tail u v hs hx hy
  have hc := analytic_tail c d hs hx hy
  have he : AnalyticAt ℝ (fun t => lead u v c d k (x t) (y t)) p := by
    unfold lead
    fun_prop
  have hf : AnalyticAt ℝ (fun t => nextTerm u v c d k (x t) (y t)) p := by
    unfold nextTerm lead
    fun_prop
  have hd : AnalyticAt ℝ (fun t => den c d k (s t) (x t) (y t)) p := by
    unfold den
    fun_prop
  unfold lastTerm
  exact ((hu.fun_sub (he.fun_mul ((AnalyticAt.fun_add
    (analyticAt_const.fun_mul (hx.fun_pow 2)) (analyticAt_const.fun_mul (hy.fun_pow 2))).div_const.fun_add
    (hs.fun_mul hc)))).fun_sub (hf.fun_mul ((analyticAt_const.fun_mul ha).fun_add
      (analyticAt_const.fun_mul hb)))).fun_div hd hn

end CQL.Repelling
