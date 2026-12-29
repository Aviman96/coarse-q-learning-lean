module

public import CQL.CyclingCorner.Inner
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

/-! # The rescaled fixed-point equation at inverse sensitivity zero -/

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

/-- The parameter pair consists of the payoff u and inverse sensitivity. -/
def meansAt (a p : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 - a.2 * logOdds p.1, a.1 - a.2 * logOdds p.1 + a.2 * logOdds p.2)

def gapEquation (w : (ℝ × ℝ) × ℝ × ℝ) := w.2 - recover (meansAt w.1 w.2)

theorem odds_smooth : ContDiffAt ℝ 1 logOdds (1/2) := by
  unfold logOdds
  fun_prop (disch := norm_num)

theorem means_smooth :
    ContDiffAt ℝ 1 (fun w : (ℝ × ℝ) × ℝ × ℝ => meansAt w.1 w.2) (0,half) := by
  have hx : ContDiffAt ℝ 1 (fun w : (ℝ × ℝ) × ℝ × ℝ => logOdds w.2.1) (0,half) :=
    odds_smooth.comp (f := fun w : (ℝ × ℝ) × ℝ × ℝ => w.2.1) (0,half) contDiffAt_snd.fst
  have hy : ContDiffAt ℝ 1 (fun w : (ℝ × ℝ) × ℝ × ℝ => logOdds w.2.2) (0,half) :=
    odds_smooth.comp (f := fun w : (ℝ × ℝ) × ℝ × ℝ => w.2.2) (0,half) contDiffAt_snd.snd
  unfold meansAt
  fun_prop

theorem means_zero (p : ℝ × ℝ) : meansAt 0 p = 0 := by simp [meansAt]

theorem equation_smooth : ContDiffAt ℝ 1 gapEquation (0,half) := by
  have hg : ContDiffAt ℝ 1 recover 0 := by
    unfold recover R Q
    fun_prop (disch := norm_num)
  exact contDiffAt_snd.sub ((show ContDiffAt ℝ 1 recover (meansAt (0:ℝ × ℝ) half) by rw [means_zero]; exact hg).comp
    (f := fun w : (ℝ × ℝ) × ℝ × ℝ => meansAt w.1 w.2) (0,half) means_smooth)

theorem equation_vertical :
    (fderiv ℝ gapEquation (0,half) ∘L .inr ℝ (ℝ × ℝ) (ℝ × ℝ)).IsInvertible := by
  have hd := (equation_smooth.differentiableAt (by simp)).hasFDerivAt.comp half
    (hasFDerivAt_prodMk_right (0:ℝ × ℝ) half)
  have he : gapEquation ∘ (fun p : ℝ × ℝ => ((0:ℝ × ℝ), p)) =
      fun p => p - half := by
    funext p
    rw [Function.comp_apply, gapEquation, means_zero, recover_zero]
  rw [he] at hd
  exact ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ),
    ((hasFDerivAt_id (𝕜 := ℝ) half).sub_const half).unique hd⟩

end Figure
end CQL.Cycling.Robust
