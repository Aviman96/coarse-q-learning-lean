module

public import CQL.Repelling.Section
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Positivity

/-! # Normal derivatives at the undamped circle -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set Filter
open scoped Topology ContDiff

def slope (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p (0,1)

theorem slope_cont {f : Plane → ℝ} {p : Plane} (hf : AnalyticAt ℝ f p) :
    ContinuousAt (slope f) p :=
  ((show ContDiffAt ℝ 1 f p from hf.contDiffAt).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

theorem has_slope {f : Plane → ℝ} {p : Plane} (hf : AnalyticAt ℝ f p) :
    HasDerivAt (fun r => f (p.1,r)) (slope f p) p.2 := by
  have h := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p.2 h rfl

theorem invertible {f : Plane → ℝ} {p : Plane} (hs : slope f p ≠ 0) :
    (fderiv ℝ f p ∘L .inr ℝ ℝ ℝ).IsInvertible := by
  have he : (fderiv ℝ f p ∘L .inr ℝ ℝ ℝ) =
      ContinuousLinearMap.toSpanSingleton ℝ (slope f p) := by
    ext
    simp [slope,ContinuousLinearMap.toSpanSingleton_apply]
  rw [he]
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ (slope f p)⁻¹)
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hs]
  · ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hs]

def axial (p : Plane) := radius p.1 (p.2,0)

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem axial_regular (p : Plane) : AnalyticAt ℝ axial p := by
  unfold axial radius sqrad third fourth
  fun_prop

theorem axial_slope : slope axial base = 2*r₀ := by
  have hd : HasDerivAt (fun r => axial (0,r)) (2*r₀) r₀ := by
    have h := (hasDerivAt_id' r₀).pow 2
    simp only [axial,radius,sqrad,zero_mul,add_zero]
    convert h using 1
    <;> simp [funext_iff]
  exact (has_slope (axial_regular base)).unique hd

namespace Section
variable {τ : Plane → ℝ} (h : Section τ)
include h

theorem drift_slope : slope (drift τ) base = period * (4*r₀) := by
  have e : (fun r => drift τ (0,r)) =ᶠ[𝓝 r₀] (fun r => period * radial r) :=
    h.on_axis.mono fun _ hr => hr.2
  exact (has_slope h.drift_regular).unique ((radial_deriv.const_mul period).congr_of_eventuallyEq e)

theorem slope_positive : 0 < slope (drift τ) base := by
  rw [h.drift_slope]
  exact mul_pos period_pos (mul_pos (by norm_num) r₀_pos)

theorem monotone_near : ∀ᶠ p in 𝓝 base, 0 < slope (drift τ) p ∧ 0 < slope axial p :=
  ((slope_cont h.drift_regular).eventually (lt_mem_nhds h.slope_positive)).and
    ((slope_cont (axial_regular base)).eventually
      (lt_mem_nhds (show 0 < slope axial base by rw [axial_slope]; exact mul_pos (by norm_num) r₀_pos)))

end Section
end CQL.Repelling
