module

public import CQL.CyclingCorner.Figure
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A uniform pair of strict gaps near the zero-share corner

The frequency of A vanishes at the limiting corner. Its assessment
has a continuous extension there because its payoff is constant.
Neither denominator of B and C vanishes there.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal

open scoped ContDiff

def Dominated (δ : ℝ) (V : Valuation Classes) : Prop :=
  V 0 - V 1 ≤ -δ ∧ V 2 - V 1 ≤ -δ

theorem analytic_values (θ : Θ) : AnalyticAt ℝ θ.values (0 : ℝ × ℝ) := by
  have hd : θ.X 0 + θ.Y 0 ≠ 0 := (add_pos (θ.X_pos zero_lt_one) (θ.Y_pos zero_lt_one)).ne'
  have hc : θ.c + θ.b * 0 ≠ 0 := by simpa using θ.c_pos.ne'
  have ha : ContDiffAt ℝ ω θ.values (0 : ℝ × ℝ) := by
    refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i <;> dsimp [Θ.values,Θ.B,Θ.C,Θ.X,Θ.Y] <;> fun_prop (disch := first | exact hd | exact hc)
  exact ha.analyticAt

theorem gap_at_zero (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ p in 𝓝 (0:ℝ × ℝ), Dominated δ ((table (-η)).values p) := by
  let θ := table (-η)
  let δ := min (η/2) (1/4:ℝ)
  have hc := (analytic_values θ).continuousAt
  have hs : θ.values 0 0 = -η := (primitives (-η)).2.2.2.1
  have ht : θ.values 0 1 = 0 := (corner_values (-η)).1
  have hz : θ.values 0 2 = -3/4 := (corner_values (-η)).2
  have hm (i : Classes) : ContinuousAt (fun p => θ.values p i - θ.values p 1) 0 :=
    ((continuous_apply i).continuousAt.comp hc).sub ((continuous_apply 1).continuousAt.comp hc)
  have h₀ : θ.values 0 0 - θ.values 0 1 < -δ := by
    rw [hs, ht]
    linarith [show δ ≤ η/2 from min_le_left _ _]
  have h₂ : θ.values 0 2 - θ.values 0 1 < -δ := by
    rw [hz,ht]
    linarith [show δ ≤ 1/4 from min_le_right _ _]
  refine ⟨δ, lt_min (half_pos hη) (by norm_num), ?_⟩
  filter_upwards [(hm 0).eventually (gt_mem_nhds h₀),
    (hm 2).eventually (gt_mem_nhds h₂)] with p hp hq
  exact ⟨le_of_lt hp,le_of_lt hq⟩

end Figure
end CQL.Cycling.Robust
