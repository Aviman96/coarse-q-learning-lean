module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Analytic derivatives along rays

For a fixed point a, use the flow x ↦ a + exp(t) • (x − a).
It starts at x and tends to a in reverse time. Its velocity is
position minus a, so repeated time derivatives can be computed by
one fixed directional operator on the ambient space.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open Filter Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ray (a x : E) (t : ℝ) := a + Real.exp t • (x-a)

theorem ray_zero (a x : E) : ray a x 0 = x := by simp [ray]

theorem ray_limit (a x : E) : Tendsto (ray a x) atBot (𝓝 a) := by
  have hh : Tendsto (ray a x) atBot (𝓝 (a + (0:ℝ) • (x-a))) :=
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.smul tendsto_const_nhds)
  simpa only [zero_smul,add_zero] using hh

theorem analytic_ray (a x : E) (t : ℝ) : AnalyticAt ℝ (ray a x) t :=
  analyticAt_const.add (analyticAt_id.rexp'.smul analyticAt_const)

theorem deriv_ray (a x : E) (t : ℝ) : HasDerivAt (ray a x) (ray a x t - a) t := by
  rw [ray,add_sub_cancel_left]
  exact ((Real.hasDerivAt_exp t).smul_const (x-a)).const_add a

def jet (a : E) (q : E → ℝ) : ℕ → E → ℝ
  | 0 => q
  | n+1 => fun x => fderiv ℝ (jet a q n) x (x-a)

variable {q : E → ℝ}

theorem analytic_jet (hq : ∀ x, AnalyticAt ℝ q x) (a : E) (n : ℕ) (x : E) :
    AnalyticAt ℝ (jet a q n) x := by
  induction n with
  | zero => exact hq x
  | succ n ih =>
    let L := ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)
    exact (L.analyticAt_bilinear _).comp (ih.fderiv.prod (analyticAt_id.sub analyticAt_const))

theorem jet_derivative (hq : ∀ x, AnalyticAt ℝ q x) (a x : E) (n : ℕ) :
    iteratedDeriv n (q ∘ ray a x) = fun t => jet a q n (ray a x t) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    exact ((analytic_jet hq a n _).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (deriv_ray a x t)).deriv

end CQL.Critical
