module

public import CQL.Critical.GenericCritical
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Continuation of a singular equilibrium in actual parameter coordinates

December 24, lines 3092–3098. In both parameter spaces retain one
coordinate for every payoff incidence. The implicit equations are
the equilibrium residual and its state determinant. Their invertible
derivative is taken in valuation and sensitivity together.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds Filter Regularity
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient extension of a parameter chart, with the unit direction
for each payoff coordinate. No probability moves on these lines. -/
structure Coordinates (H : MenuSupport S) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] where
  read : E → Raw H
  axis : Incidence H → E
  analytic : ∀ q, AnalyticAt ℝ read q
  move : ∀ q e (t : ℝ), read (q + t • axis e) =
    ((read q).1, (read q).2 + t • Pi.single e 1)

def payoffCoordinates (m : PositiveSimplex (Menu H)) : Coordinates H (Incidence H → ℝ) where
  read π := (m.val,π)
  axis e := Pi.single e 1
  analytic _ := analyticAt_const.prod analyticAt_id
  move _ _ _ := rfl

def jointCoordinates (base : Menu H) : Coordinates H (ParameterCoordinates H) where
  read q := (restoreSimplexCoordinates base q.1,q.2)
  axis e := (0,Pi.single e 1)
  analytic q := by
    refine AnalyticAt.prod ?_ analyticAt_snd
    have hfst := analyticAt_pi_iff.mp (show AnalyticAt ℝ Prod.fst q from analyticAt_fst)
    apply analyticAt_pi_iff.mpr
    intro i
    by_cases h : i = base
    · simp only [restoreSimplexCoordinates, dite_eq_left h]
      exact analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun j _ =>
        hfst j)
    simp only [restoreSimplexCoordinates, dite_eq_right h]
    exact hfst _
  move _ _ _ := by simp

theorem read_joint (base : Menu H) (p : Parameters H) :
    (jointCoordinates base).read (parameterCoordinates base p) = data p := by
  simp only [jointCoordinates, parameterCoordinates_apply,
    restore_simplexCoordinates base p.mass p.sum_mass, data]

variable (Q : Coordinates H E) {q : E} {p : Parameters H}
    {β : Sensitivity} {v : Valuation S}

def atChart (q : E) (x : Plane S) : Valuation S :=
  ambientEquation (Q.read q,x)

theorem atChart_eq (hq : Q.read q = data p) :
    atChart Q q = equation ⟨H,p⟩ := by
  unfold atChart
  rw [hq]
  exact slice_eq p

theorem analytic_atChart (hq : Q.read q = data p) (x : Plane S) :
    AnalyticAt ℝ (Function.uncurry (atChart Q)) (q,x) :=
  (analytic_ambientEquation p x).comp_of_eq
    (f := fun z : E × Plane S => (Q.read z.1,z.2))
    (((Q.analytic q).comp analyticAt_fst).prod analyticAt_snd) (Prod.ext hq rfl)

/-- Analytic germ of the entire fold. The final field gives both
existence and uniqueness for the singular points in a neighborhood. -/
structure Branch (q : E) (x : Plane S) (f : E → Plane S) : Prop where
  center : f q = x
  analytic : AnalyticAt ℝ f q
  simple : ∀ᶠ u in 𝓝 q, 0 < (f u).2 ∧ foldJacobian (atChart Q u) (f u) ≠ 0
  graph : ∀ᶠ z : E × Plane S in 𝓝 (q,x),
    foldMap (atChart Q z.1) z.2 = 0 ↔ f z.1 = z.2

variable {Q} {x : Plane S} {f : E → Plane S}

theorem Branch.realizes (h : Branch Q q x f) :
    ∀ᶠ u in 𝓝 q, foldMap (atChart Q u) (f u) = 0 := by
  have ht : Tendsto (fun u => (u,f u)) (𝓝 q) (𝓝 (q,x)) := by
    rw [← h.center]
    exact continuousAt_id.prodMk h.analytic.continuousAt
  exact (ht.eventually h.graph).mono fun _ hu => hu.mpr rfl

theorem branch_exists [CompleteSpace E] (hq : Q.read q = data p)
    (hv : IsSVE ⟨H,p⟩ β v) (hs : ¬ RegularAt ⟨H,p⟩ β v)
    (hj : foldJacobian (equation ⟨H,p⟩) (v,(β:ℝ)) ≠ 0) :
    ∃ f, Branch Q q (v,(β:ℝ)) f := by
  let x : Plane S := (v,(β:ℝ))
  let G (z : E × Plane S) := foldMap (atChart Q z.1) z.2
  have he : G (q,x) = 0 := by
    rw [show G (q,x) = foldMap (atChart Q q) x from rfl,atChart_eq Q hq]
    exact Prod.ext ((equation_iff _ _ _).mpr hv)
      (not_ne_iff.mp (mt (state_regular _ _ _).mp hs))
  have ha := analytic_atChart Q hq x
  have hg : AnalyticAt ℝ G (q,x) := ha.prod (state_parameters ha)
  have hc : ContDiffAt ℝ ω G (q,x) := hg.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ G (q,x) ∘L .inr ℝ E (Plane S)).IsInvertible := by
    have hh := hg.differentiableAt.hasFDerivAt.comp (f := fun y : Plane S => (q,y))
      x (hasFDerivAt_prodMk_right q x)
    change HasFDerivAt (foldMap (atChart Q q)) _ x at hh
    rw [atChart_eq Q hq] at hh
    let L := fderiv ℝ (foldMap (equation ⟨H,p⟩)) x
    exact ⟨L.toContinuousLinearEquivOfDetNeZero hj,
      (L.coe_toContinuousLinearEquivOfDetNeZero hj).trans hh.fderiv⟩
  let b := hc.implicitFunction hn hi
  have hb : b q = x := hc.implicitFunction_apply_self hn hi
  have hab : AnalyticAt ℝ b q := (hc.contDiffAt_implicitFunction hn hi).analyticAt
  refine ⟨b,hb,hab,?_,?_⟩
  · have ht : Tendsto (fun u => (u,b u)) (𝓝 q) (𝓝 (q,x)) := by
      rw [← hb]
      exact continuousAt_id.prodMk hab.continuousAt
    have hj' : foldJacobian (atChart Q q) x ≠ 0 := by rw [atChart_eq Q hq]; exact hj
    exact ht.eventually ((continuous_snd.snd.continuousAt.eventually
      (lt_mem_nhds (singular_pos hv hs))).and
      ((fold_parameters ha).continuousAt.eventually_ne hj'))
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with z hz
  rw [he] at hz
  exact hz

end CQL.DistinctFolds
