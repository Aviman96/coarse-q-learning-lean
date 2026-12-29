module

public import CQL.Equilibrium.ContinuationBranch
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# An analytic equation for scores modulo constants at inverse sensitivity zero

Use the selected coordinate as the valuation intercept. This keeps the
unknown in the original valuation space, with the same number of equations.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled
open Set Filter Regularity.Continuation
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def plant (p : Parameters H) : ReducedTree S := ⟨H,p⟩

def data (x : Parameters H × ℝ) : Ambient H := ((x.1.mass,x.1.payoff),x.2)

theorem data_continuous : Continuous (data (H := H)) := by
  have hc := (parametersHomeomorphProd H).continuous.comp
    (continuous_fst (Y := ℝ))
  exact ((continuous_subtype_val.comp hc.fst).prodMk hc.snd).prodMk continuous_snd

def intercept (i : S) : Valuation S →L[ℝ] Valuation S :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i

def value (i : S) (ε : ℝ) (y : Valuation S) := intercept i y + ε • y

def equation (i : S) (z : Ambient H × Valuation S) : Valuation S :=
  drift ((z.1.1,1),z.2) + z.2 - value i z.1.2 z.2

theorem equation_data (i : S) (p : Parameters H) (ε : ℝ) (y : Valuation S) :
    equation i (data (p,ε),y) = assessment (plant p) 1 y - value i ε y := by
  change drift (coords (p,1),y) + y - value i ε y = _
  rw [drift_coords]
  change assessment (plant p) 1 y - y + y - value i ε y = _
  rw [sub_add_cancel]

theorem equation_analytic (i : S) (p : Parameters H) (y : Valuation S) :
    AnalyticAt ℝ (equation i) (data (p,0),y) := by
  have h : AnalyticAt ℝ (fun z : Ambient H × Valuation S => ((z.1.1,(1:ℝ)),z.2))
      (data (p,0),y) :=
    ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_const).prod analyticAt_snd
  have hd := (analytic_drift (p,1) y).comp
    (f := fun z : Ambient H × Valuation S => ((z.1.1,(1:ℝ)),z.2)) (x := (data (p,0),y)) h
  exact (hd.fun_add analyticAt_snd).fun_sub
    (((intercept i).analyticAt y |>.comp
      (f := fun z : Ambient H × Valuation S => z.2) (x := (data (p,0),y)) analyticAt_snd).fun_add
      ((analyticAt_snd.comp analyticAt_fst).fun_smul analyticAt_snd))

theorem equation_derivative (i : S) (p : Parameters H) (y : Valuation S) :
    (fderiv ℝ (equation i) (data (p,0),y) ∘L .inr ℝ (Ambient H) (Valuation S)) =
      fderiv ℝ (assessment (plant p) 1) y - intercept i := by
  have h := (equation_analytic i p y).differentiableAt.hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (data (p,0)) y)
  simp only [Function.comp_def,equation_data,value,zero_smul,add_zero] at h
  exact h.unique (((hasFDerivAt_assessment (plant p) 1 y).differentiableAt.hasFDerivAt).sub
    ((intercept i).hasFDerivAt))

end CQL.Scaled
