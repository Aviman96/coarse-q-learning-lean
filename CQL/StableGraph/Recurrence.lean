module

public import CQL.StableGraph.Equation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Linarith

/-!
# An analytic start and a convergent sequence of actual scales

The equation on the compact interval produces a tail staying in any
prescribed neighborhood. Its value at scale zero must be the fixed
point by contraction on the invariant fiber.
-/

@[expose] public section
noncomputable section
namespace CQL.StableGraph

open Set Filter AnalyticFlow
open scoped unitInterval Topology

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

variable [CompleteSpace N] [CompleteSpace E] {B : E × N → E} {x : E}

theorem StepAt.sequence (h : StepAt B x) (a : I) (ha : (a:ℝ) < 1)
    {P : E × N → Prop} (hp : ∀ᶠ z in 𝓝 (x,(0:N)), P z) :
    ∃ g : N → E, g 0 = x ∧ AnalyticAt ℝ g 0 ∧
      ∀ᶠ d in 𝓝 (0:N), ∃ q : ℕ → E, q 0 = g d ∧ Tendsto q atTop (𝓝 x) ∧
        ∀ n : ℕ, P (q (n+1), (a:ℝ)^n • d) ∧ q n = B (q (n+1), (a:ℝ)^n • d) := by
  obtain ⟨u,hu,han,he⟩ := h.analytic_tail a
  let eval : C(I,E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (1:I)
  refine ⟨fun d => eval (u d), by dsimp only; rw [hu]; rfl, (eval.analyticAt _).comp han, ?_⟩
  have hc : Tendsto u (𝓝 0) (𝓝 (ContinuousMap.const I x)) := by
    rw [← hu]
    exact han.continuousAt.tendsto
  have hc₀ : Tendsto (fun d => u d 0) (𝓝 0) (𝓝 x) :=
    ((ContinuousMap.evalCLM ℝ (0:I) (M := E)).continuous.tendsto _).comp hc
  have hc₂ : Tendsto (fun d => (d,u d)) (𝓝 0) (𝓝 (0,ContinuousMap.const I x)) :=
    tendsto_id.prodMk_nhds hc
  filter_upwards [he,hc₀.eventually h.shrinks,hc₂.eventually (near_scales a hp)]
    with d hd hd₀ hp'
  have hu₀ : u d 0 = x := by
    have hz : u d 0 = B (u d 0,0) := by simpa using hd 0
    rw [← hz] at hd₀
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u d 0 - x)]))
  have hap : ∀ n : ℕ, ((a^n : I) : ℝ) = (a:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← ih]
      rfl
  have ht : Tendsto (fun n : ℕ => a^n) atTop (𝓝 (0:I)) := by
    rw [tendsto_subtype_rng]
    simp only [hap]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one a.2.1 ha
  have hlim := ((u d).continuous.tendsto _).comp ht
  rw [hu₀] at hlim
  refine ⟨fun n => u d (a^n), by dsimp only; rw [pow_zero]; rfl, hlim, fun n => ?_⟩
  dsimp only
  rw [pow_succ', ← hap]
  exact ⟨hp' (a^n), hd (a^n)⟩

end CQL.StableGraph
