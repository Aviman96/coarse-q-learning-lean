module

public import CQL.Monodromy.Chart
public import CQL.AnalyticFlow.Finite
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The normal component of the physical time map

The lower three coordinates solve the same scalar linear equation
even for paths with nonzero initial discrepancies. This identity
is proved along actual finite chart segments.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Monodromy
open Real Set Filter
open scoped Topology ContDiff
variable {β : Sensitivity} {u v : JointChart} {t P : ℝ}

open AnalyticFlow

def timeMap (β : Sensitivity) (t : ℝ) (z : JointChart) : JointChart :=
  flow admissible (chartDrift β) (z,t)

theorem normal_segment (h : Reaches admissible (chartDrift β) u t v) :
    v.2 = exp (-t) • u.2 := by
  obtain ⟨γ,h₀,h₁,_,hd⟩ := h
  rw [← h₁,← h₀]
  funext i
  have hf (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivWithinAt (fun r => exp r * (γ r).2 i) 0 (uIcc 0 t) s := by
    have hh := hasDerivWithinAt_pi.mp (hd s hs).snd i
    apply ((hasDerivAt_exp s).hasDerivWithinAt.mul hh).congr_deriv
    change exp s * (γ s).2 i + exp s * -(γ s).2 i = 0
    ring
  have hb := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) hf (C := 0) (by simp) left_mem_uIcc right_mem_uIcc
  have he : exp t * (γ t).2 i = (γ 0).2 i := by
    simpa [Real.norm_eq_abs, sub_eq_zero] using hb
  change (γ t).2 i = exp (-t) * (γ 0).2 i
  rw [exp_neg,← he,inv_mul_cancel_left₀ (exp_pos _).ne']

theorem normal_map (h : Reaches admissible (chartDrift β) u t v) :
    timeMap β t u = v ∧
    ∀ᶠ z in 𝓝 u, Reaches admissible (chartDrift β) z t (timeMap β t z) ∧
      (timeMap β t z).2 = exp (-t) • z.2 := by
  refine ⟨h.flow_eq (analytic_drift β),?_⟩
  have hc : ContinuousAt (fun z : JointChart => (z,t)) u := continuousAt_id.prodMk continuousAt_const
  have ho := isOpen_domain open_chart (analytic_drift β)
  filter_upwards [hc.eventually (ho.eventually_mem h.mem_domain)] with z hz
  exact ⟨reaches_flow hz,normal_segment (reaches_flow hz)⟩

theorem analytic_timeMap (h : Reaches admissible (chartDrift β) u t v) :
    AnalyticAt ℝ (timeMap β t) u := by
  have ha := analyticOnNhd_flow open_chart (analytic_drift β) _ h.mem_domain
  exact ha.comp (f := fun z : JointChart => (z,t)) (x := u)
    (analyticAt_id.prod analyticAt_const)

end CQL.Cycling.Monodromy
