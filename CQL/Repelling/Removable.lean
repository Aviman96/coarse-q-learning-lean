module

public import CQL.Examples.BalancedTaylor
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

/-! # Analyticity of the exact scaled exponential quotient -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample Real Filter
open scoped Topology

theorem remove {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (ha : ∀ t, AnalyticAt ℝ (fun x => x * f x) t) (t : ℝ) : AnalyticAt ℝ f t := by
  let g := dslope (fun x => (x - (0:ℝ)) • f x) 0
  have hg (x : ℝ) : AnalyticAt ℝ g x := by
    unfold g
    apply AnalyticAt.dslope
    simpa only [sub_zero,smul_eq_mul] using ha x
  have he : g =ᶠ[𝓝[≠] (0:ℝ)] f :=
    (eqOn_dslope_sub_smul f 0).eventuallyEq_of_mem self_mem_nhdsWithin
  have hz : g 0 = f 0 := tendsto_nhds_unique_of_eventuallyEq
    (hg 0).continuousAt.continuousWithinAt hc.continuousWithinAt he
  have hh : g = f := by
    funext x
    rcases eq_or_ne x 0 with rfl|hx
    · exact hz
    · exact dslope_sub_smul_of_ne f hx
  exact hh ▸ hg t

theorem analytic_remainder (t : ℝ) : AnalyticAt ℝ remainder t := by
  apply remove remainder_continuous
  apply remove (continuousAt_id.mul remainder_continuous)
  apply remove (continuousAt_id.mul (continuousAt_id.mul remainder_continuous))
  have he : (fun x => x * (x * (x * remainder x))) =
      fun x => exp x - 1 - x - x^2/2 := by
    funext x
    by_cases h : x = 0
    · simp [h]
    · rw [remainder,ite_eq_right h]
      field_simp
  change ∀ t, AnalyticAt ℝ (fun x => x * (x * (x * remainder x))) t
  rw [he]
  intro x
  exact ((analyticAt_rexp.fun_sub analyticAt_const).fun_sub analyticAt_id).fun_sub
    (analyticAt_id.fun_pow 2).div_const

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {s x y : E → ℝ}

theorem analytic_quotient (hs : AnalyticAt ℝ s p) (hx : AnalyticAt ℝ x p) :
    AnalyticAt ℝ (fun t => quotient (s t) (x t)) p := by
  have hr := (analytic_remainder (s p * x p)).comp_of_eq (hs.fun_mul hx) rfl
  unfold quotient
  exact (hx.fun_add (hs.fun_mul (hx.fun_pow 2).div_const)).fun_add ((hs.fun_pow 2).fun_mul ((hx.fun_pow 3).fun_mul hr))

end CQL.Repelling
