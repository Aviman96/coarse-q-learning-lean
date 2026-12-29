module

public import CQL.StableGraph.Scale
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum

/-!
# Invertibility of the equation for the complete tail

A radial bound at zero discrepancy suffices for the derivative estimate
on the entire path space. No pairwise estimate for nonlinear trajectories
is used for this step.
-/

@[expose] public section
noncomputable section
namespace CQL.StableGraph

open Set Filter AnalyticFlow
open scoped unitInterval Topology ContDiff

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

variable {B : E × N → E} {x : E}

structure StepAt (B : E × N → E) (x : E) : Prop where
  analytic : AnalyticAt ℝ B (x,0)
  fixed : B (x,0) = x
  shrinks : ∀ᶠ y in 𝓝 x, ‖B (y,0) - x‖ ≤ (1/2:ℝ) * ‖y - x‖

def equation (a : I) (B : E × N → E) (p : N × C(I,E)) := p.2 - step a B p

namespace StepAt

variable [CompleteSpace E] (h : StepAt B x)
include h

theorem norm_step (a : I) :
    ‖fderiv ℝ (fun u : C(I,E) => step a B (0,u)) (ContinuousMap.const I x)‖ ≤ 1/2 := by
  apply norm_fderiv_le_of_lip' ℝ (by norm_num)
  have hc : Tendsto (fun u : C(I,E) => ((0:N),u)) (𝓝 (ContinuousMap.const I x))
      (𝓝 (0,ContinuousMap.const I x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h.shrinks
  filter_upwards [hc.eventually (near_step a h.analytic), Metric.ball_mem_nhds _ hr]
    with u hu hur
  rw [step_const a h.fixed]
  refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))).mpr fun s => ?_
  have hy : u (a*s) ∈ Metric.ball x r :=
    (ContinuousMap.dist_apply_le_dist (f := u) (g := ContinuousMap.const I x) (a*s)).trans_lt
      (Metric.mem_ball.mp hur)
  rw [ContinuousMap.sub_apply, hu s, ContinuousMap.const_apply]
  simp only [smul_zero]
  exact (hb hy).trans (mul_le_mul_of_nonneg_left
    ((u - ContinuousMap.const I x).norm_coe_le_norm (a*s)) (by norm_num))

theorem invertible (a : I) :
    (fderiv ℝ (equation a B) (0,ContinuousMap.const I x) ∘L
      .inr ℝ N C(I,E)).IsInvertible := by
  let c := ContinuousMap.const I x
  let f := fun u : C(I,E) => step a B (0,u)
  have hd := (step_analytic a h.analytic).differentiableAt
  have hf : DifferentiableAt ℝ f c := hd.comp c (differentiableAt_const _ |>.prodMk
    differentiableAt_id)
  have he := (differentiableAt_snd.sub hd).hasFDerivAt.comp c
    (hasFDerivAt_prodMk_right (0:N) c)
  have hder : (1 - fderiv ℝ f c) =
      fderiv ℝ (equation a B) (0,c) ∘L .inr ℝ N C(I,E) :=
    ((hasFDerivAt_id (𝕜 := ℝ) c).sub hf.hasFDerivAt).unique he
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (x := fderiv ℝ f c)
    (show ‖fderiv ℝ f c‖ < 1 from (h.norm_step a).trans_lt (by norm_num))
  exact ⟨ContinuousLinearEquiv.ofUnit u, hu.trans hder⟩

theorem analytic_tail [CompleteSpace N] (a : I) :
    ∃ u : N → C(I,E), u 0 = ContinuousMap.const I x ∧ AnalyticAt ℝ u 0 ∧
      ∀ᶠ d in 𝓝 (0:N), ∀ s : I, u d s = B (u d (a*s), (s:ℝ) • d) := by
  have ha : ContDiffAt ℝ ω (equation a B) (0,ContinuousMap.const I x) :=
    (analyticAt_snd.fun_sub (step_analytic a h.analytic)).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := h.invertible a
  let u := ha.implicitFunction hn hi
  have hu : u 0 = ContinuousMap.const I x := ha.implicitFunction_apply_self hn hi
  have han : AnalyticAt ℝ u 0 := (ha.contDiffAt_implicitFunction hn hi).analyticAt
  refine ⟨u,hu,han,?_⟩
  have hc : Tendsto (fun d => (d,u d)) (𝓝 0) (𝓝 (0,ContinuousMap.const I x)) :=
    tendsto_id.prodMk_nhds (hu ▸ han.continuousAt.tendsto)
  filter_upwards [hc.eventually (near_step a h.analytic), ha.eventually_apply_implicitFunction hn hi]
    with d hd he s
  have hz : equation a B (0,ContinuousMap.const I x) = 0 := by
    rw [equation, step_const a h.fixed, sub_self]
  have hv : u d = step a B (d,u d) := sub_eq_zero.mp (he.trans hz)
  exact (congrArg (fun v : C(I,E) => v s) hv).trans (hd s)

end StepAt

end CQL.StableGraph
