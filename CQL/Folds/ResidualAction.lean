module

public import CQL.Folds.PayoffAction

/-!
# An analytic representative on ambient mass and payoff coordinates

Only the embedding uses the simplex restriction. The map in the
valuation and the real parameter is analytic across sensitivity zero.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Regularity.Continuation MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

abbrev Raw (H : MenuSupport S) := (Menu H → ℝ) × (Incidence H → ℝ)

def data (p : Parameters H) : Raw H := (p.mass,p.payoff)

theorem data_continuous : Continuous (data (H := H)) := by
  have hc := (parametersHomeomorphProd H).continuous
  exact (continuous_subtype_val.comp hc.fst).prodMk hc.snd

def ambient (x : Raw H × Plane S) : Valuation S :=
  drift ((x.1,1),x.2.2 • x.2.1) + x.2.2 • x.2.1

theorem ambient_eq (p : Parameters H) (x : Plane S) :
    ambient (data p,x) = evaluate ⟨H,p⟩ x := by
  change drift (coords (p,1),x.2 • x.1) + x.2 • x.1 = _
  rw [drift_coords,normalizedDrift,sub_add_cancel]
  rfl

theorem analytic_ambient (p : Parameters H) (x : Plane S) :
    AnalyticAt ℝ ambient (data p,x) := by
  have hs : AnalyticAt ℝ (fun y : Raw H × Plane S => y.2.2 • y.2.1) (data p,x) :=
    (analyticAt_snd.smul analyticAt_fst).comp analyticAt_snd
  have hd : AnalyticAt ℝ (fun y : Raw H × Plane S =>
      ((y.1,(1:ℝ)),y.2.2 • y.2.1)) (data p,x) :=
    (analyticAt_fst.prod analyticAt_const).prod hs
  have ha : AnalyticAt ℝ (drift (H := H))
      ((data p,(1 : ℝ)),x.2 • x.1) := analytic_drift (p,1) (x.2 • x.1)
  exact (ha.comp (f := fun y : Raw H × Plane S =>
    ((y.1,(1:ℝ)),y.2.2 • y.2.1)) hd).add hs

theorem analytic_evaluate (T : ReducedTree S) (x : Plane S) :
    AnalyticAt ℝ (evaluate T) x := by
  have he : evaluate T = fun y => ambient (data T.parameters,y) :=
    funext fun y => (ambient_eq T.parameters y).symm
  rw [he]
  exact (analytic_ambient T.parameters x).comp (analyticAt_const.prod analyticAt_id)

theorem analytic_equation (T : ReducedTree S) (x : Plane S) :
    AnalyticAt ℝ (equation T) x :=
  analyticAt_fst.sub (analytic_evaluate T x)

theorem ae_action (T : ReducedTree S) (μ : MeasureTheory.Measure (Valuation S × Valuation S))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, Good (equation (changePayoff T p.1 p.2)) := by
  simp_rw [equation_act]
  exact good_scale (analytic_evaluate T) μ

end CQL.Folds
