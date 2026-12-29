module

public import CQL.Core.ParameterSpace
public import CQL.Core.Dynamics
public import CQL.Equilibrium.ContinuationCover
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The equilibrium equation with variable parameters

December C.3, lines 3731–3739 and 3759–3763. Use an ambient space only
for differentiation. On the actual model space the mass vector belongs
to the positive simplex and sensitivity belongs to the closed half-line.
Only positivity at the center is needed for analyticity of the quotients.
-/

@[expose] public section
noncomputable section

namespace CQL.Regularity.Continuation
open Filter Set
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

abbrev Point (H : MenuSupport S) := Parameters H × Sensitivity

abbrev Ambient (H : MenuSupport S) :=
  ((Menu H → ℝ) × (Incidence H → ℝ)) × ℝ

variable {H : MenuSupport S}

def tree (x : Point H) : ReducedTree S := ⟨H,x.1⟩

def coords (x : Point H) : Ambient H := ((x.1.mass,x.1.payoff),(x.2 : ℝ))

theorem continuous_coords : Continuous (coords (H := H)) := by
  have hc := (parametersHomeomorphProd H).continuous.comp
    (continuous_fst (Y := Sensitivity))
  exact ((continuous_subtype_val.comp hc.fst).prodMk hc.snd).prodMk
    (NNReal.continuous_coe.comp continuous_snd)

def scaledScore (z : Ambient H × Valuation S) (i : S) : ℝ := z.1.2 * z.2 i

def choiceWeight (z : Ambient H × Valuation S) (i : S) (u : Menu H) : ℝ :=
  z.1.1.1 u * logit 1 (scaledScore z) u.val i

def drift (z : Ambient H × Valuation S) : Valuation S :=
  (fun i =>
    (∑ u ∈ menusFor H i, choiceWeight z i u * extendIncidences H z.1.1.2 u.val i) /
    (∑ u ∈ menusFor H i, choiceWeight z i u)) - z.2

private theorem weight_coords (x : Point H) (v : Valuation S) (i : S) (u : Menu H) :
    choiceWeight (coords x,v) i u = x.1.mass u * logit x.2 v u.val i := by
  simp [choiceWeight,coords,logit,logitDenom,scaledScore]

/-- Specializing all real coordinates recovers the original normalized equation. -/
theorem drift_coords (x : Point H) (v : Valuation S) :
    drift (coords x,v) = normalizedDrift (tree x) x.2 v := by
  simp only [drift,weight_coords]
  rfl

private theorem analytic_eval {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] {f : E → I → ℝ} {a : E} (h : AnalyticAt ℝ f a) (i : I) :
    AnalyticAt ℝ (fun y => f y i) a :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).analyticAt (f a)).comp h

private theorem analytic_weight (z : Ambient H × Valuation S) (i : S)
    (u : Menu H) (hu : u ∈ menusFor H i) :
    AnalyticAt ℝ (fun y => choiceWeight y i u) z := by
  have hb : AnalyticAt ℝ (fun y => y.1.2) z := analyticAt_snd.comp analyticAt_fst
  have he (j : S) : AnalyticAt ℝ (fun y => Real.exp (scaledScore y j)) z :=
    (hb.fun_mul (analytic_eval analyticAt_snd j)).rexp'
  have hm : AnalyticAt ℝ (fun y => y.1.1.1) z :=
    analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)
  simp only [choiceWeight,logit_of_mem _ _ (mem_menusFor.mp hu),logitDenom,NNReal.coe_one,one_mul]
  apply (analytic_eval hm u).fun_mul
  apply (he i).fun_div (Finset.analyticAt_fun_sum _ fun j _ => he j)
  exact (Finset.sum_pos (fun j _ => Real.exp_pos (scaledScore z j)) (H.menu_ne _ u.property)).ne'

private theorem analytic_payoff (z : Ambient H × Valuation S) (i : S)
    (u : Menu H) (hu : u ∈ menusFor H i) :
    AnalyticAt ℝ (fun y => extendIncidences H y.1.1.2 u.val i) z := by
  have h : AnalyticAt ℝ (fun y => y.1.1.2) z :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  simp only [extendIncidences_apply H _ u.property (mem_menusFor.mp hu)]
  exact analytic_eval h _

theorem analytic_drift (x : Point H) (v : Valuation S) :
    AnalyticAt ℝ drift (coords x,v) := by
  unfold drift
  apply AnalyticAt.fun_sub _ analyticAt_snd
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.fun_div
  · apply Finset.analyticAt_fun_sum
    intro u hu
    exact (analytic_weight _ i u hu).fun_mul (analytic_payoff _ i u hu)
  · exact Finset.analyticAt_fun_sum _ fun u hu => analytic_weight _ i u hu
  · simp only [weight_coords]
    exact (propensity_pos (tree x) x.2 v i).ne'

/-- The right partial derivative is the true fixed-parameter valuation derivative. -/
theorem partial_drift (x : Point H) (v : Valuation S) :
    (fderiv ℝ drift (coords x,v) ∘L .inr ℝ (Ambient H) (Valuation S)) =
      fderiv ℝ (normalizedDrift (tree x) x.2) v := by
  have h := (analytic_drift x v).differentiableAt.hasFDerivAt.comp v
    (hasFDerivAt_prodMk_right (coords x) v)
  simp only [Function.comp_def,drift_coords] at h
  exact h.fderiv.symm

theorem continuous_embed :
    Continuous (fun z : Point H × Valuation S => (coords z.1,z.2)) :=
  (continuous_coords.comp continuous_fst).prodMk continuous_snd

theorem continuous_drift :
    Continuous (fun z : Point H × Valuation S => normalizedDrift (tree z.1) z.1.2 z.2) := by
  simp_rw [← drift_coords]
  exact continuous_iff_continuousAt.mpr fun z =>
    (analytic_drift z.1 z.2).continuousAt.comp
      (f := fun z : Point H × Valuation S => (coords z.1,z.2)) continuous_embed.continuousAt

/-- Operator norm continuity, including changes of all masses, payoffs and sensitivity. -/
theorem continuous_derivative :
    Continuous (fun z : Point H × Valuation S =>
      fderiv ℝ (normalizedDrift (tree z.1) z.1.2) z.2) := by
  simp_rw [← partial_drift]
  apply Continuous.clm_comp _ continuous_const
  exact continuous_iff_continuousAt.mpr fun z =>
    (analytic_drift z.1 z.2).fderiv.continuousAt.comp
      (f := fun z : Point H × Valuation S => (coords z.1,z.2)) continuous_embed.continuousAt

end CQL.Regularity.Continuation
