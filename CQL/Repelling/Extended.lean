module

public import CQL.Repelling.Analytic
public import CQL.Examples.BalancedDrift
public import CQL.AnalyticFlow.Transversal
import Mathlib.Tactic.Positivity

/-! # An analytic system with an accumulated radial displacement -/

@[expose] public section
noncomputable section
namespace CQL.Repelling
open Examples.BalancedExample PlanarReturn Real AnalyticFlow Set

attribute [local fun_prop] analyticAt_fst analyticAt_snd

abbrev State := ℝ × Plane × ℝ

def field (u : State) : State := (0,scaled u.1 u.2.1,reducedDrift u.1 u.2.1)
def start (p : Plane) : State := (p.1,(p.2,0),0)
def sectionY (u : State) := u.2.1.2

theorem analytic_start (p : Plane) : AnalyticAt ℝ start p := by
  unfold start
  fun_prop

theorem analytic_cubic (p : State) :
    AnalyticAt ℝ (fun u : State => cubic u.1 u.2.1) p := by
  have hs : AnalyticAt ℝ (fun u : State => u.1) p := analyticAt_fst
  have hx : AnalyticAt ℝ (fun u : State => u.2.1.1) p := by fun_prop
  have hy : AnalyticAt ℝ (fun u : State => back u.2.1) p := by unfold back; fun_prop
  have a := analytic_last 0 (-1) 21 20 1 hs hx hy (by unfold den; positivity)
  have b := analytic_last 1 0 7 8 1 hs hx hy (by unfold den; positivity)
  have c := analytic_last (-1) 1 7 20 27 hs hx hy (by unfold den; positivity)
  unfold cubic combine
  exact (a.fun_sub c).prod (((a.fun_sub c).fun_neg.div_const).fun_add
    (analyticAt_const.fun_mul (b.fun_sub c)).div_const)

theorem analytic_scaled (p : State) :
    AnalyticAt ℝ (fun u : State => scaled u.1 u.2.1) p := by
  have hc := analytic_cubic p
  have hq : AnalyticAt ℝ (fun u : State => quad u.2.1) p := by unfold quad; fun_prop
  have hr : AnalyticAt ℝ (fun u : State => spin (1/18) u.2.1) p := by unfold spin; fun_prop
  simp only [scaled_expansion]
  exact (hr.fun_add (analyticAt_fst.fun_smul hq)).fun_add
    ((analyticAt_fst.fun_pow 2).fun_smul (hc.fun_sub (by fun_prop)))

theorem analytic_drift (p : State) :
    AnalyticAt ℝ (fun u : State => reducedDrift u.1 u.2.1) p := by
  have hc := analytic_cubic p
  have hq : AnalyticAt ℝ (fun u : State => quad u.2.1) p := by unfold quad; fun_prop
  have hr : AnalyticAt ℝ (fun u : State => spin (1/18) u.2.1) p := by unfold spin; fun_prop
  unfold reducedDrift d2 d3 d4
  fun_prop

theorem analytic : AnalyticOnNhd ℝ field univ :=
  fun p _ => analyticAt_const.prod ((analytic_scaled p).prod (analytic_drift p))

end CQL.Repelling
