module

public import CQL.StableGraph.Coordinates
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# The robust skew field and the actual joint flow

The two share equations hold along any physical trajectory. The normal
equations are scalar and independent of both payoffs and sensitivity.
Backward segments below lie in the open positive-frequency set.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust.Θ

open Set Filter AnalyticFlow StableGraph
open scoped Topology ContDiff

variable (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
  {z : JointChart} {y : Joint} {p : ℝ × ℝ} {t : ℝ}

def skewField (β : Sensitivity) (z : JointChart) : JointChart :=
  (shares β (θ.physicalAt z).1 - z.1, -z.2)

theorem analytic_skewField (β : Sensitivity) :
    AnalyticOnNhd ℝ (θ.skewField β) θ.chartOpen := by
  intro z hz
  have hc : ContDiff ℝ ω (shares β) := by unfold shares; fun_prop
  have ha : ContDiffAt ℝ ω θ.physicalAt z := (θ.analytic_physicalAt z hz).contDiffAt
  exact (((hc.contDiffAt.comp z ha.fst).sub contDiffAt_fst).prodMk contDiffAt_snd.neg).analyticAt

theorem skew_plane (β : Sensitivity) (hp : ∀ i, 0 < θ.freq p i) :
    θ.skewField β (p,0) = (θ.field β p,0) := by
  rw [skewField,field,θ.values_eq_of_freq_pos hp]
  simp only [physicalAt,statisticAt,sufficientToJoint, add_zero, neg_zero]
  rfl

theorem read_curve {γ : ℝ → Joint} {J : Set ℝ}
    (hγ : IsJointTrajectoryOn θ.tree β γ J) :
    IsIntegralCurveOn (θ.readJoint ∘ γ) (fun _ => θ.skewField β) J := by
  intro s hs
  change HasDerivWithinAt _ (θ.skewField β (θ.readJoint (γ s))) J s
  rw [skewField,θ.physical_read (hγ.1 hs)]
  apply HasDerivWithinAt.prodMk (θ.project_derivWithin hγ hs)
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  have hd := θ.discrepancy_derivWithin hγ hs i
  rw [zero_sub] at hd
  exact hd

theorem normal_segment {w : JointChart}
    (h : Reaches θ.chartOpen (θ.skewField β) z t w) : w.2 = Real.exp (-t) • z.2 := by
  obtain ⟨γ,h₀,h₁,_,hd⟩ := h
  rw [← h₁,← h₀]
  funext i
  have hf (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivWithinAt (fun r => Real.exp r * (γ r).2 i) 0 (uIcc 0 t) s := by
    have hh := hasDerivWithinAt_pi.mp (hd s hs).snd i
    apply ((Real.hasDerivAt_exp s).hasDerivWithinAt.mul hh).congr_deriv
    change Real.exp s * (γ s).2 i + Real.exp s * -(γ s).2 i = 0
    ring
  have hb := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) hf (C := 0) (by simp) left_mem_uIcc right_mem_uIcc
  have he : Real.exp t * (γ t).2 i = (γ 0).2 i := by
    simpa [Real.norm_eq_abs, sub_eq_zero] using hb
  change (γ t).2 i = Real.exp (-t) * (γ 0).2 i
  rw [Real.exp_neg,← he,inv_mul_cancel_left₀ (Real.exp_pos _).ne']

end CQL.Cycling.Robust.Θ
