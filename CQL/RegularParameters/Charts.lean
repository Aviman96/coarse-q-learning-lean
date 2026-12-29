module

public import CQL.RegularParameters.Geometry
public import CQL.RegularParameters.Rank
import Mathlib.Analysis.Analytic.Constructions

/-!
# Parameter charts and the universal equilibrium manifold

December 24, Appendix B, lines 2931–2956. In both charts the incidence
coordinates vary freely. The mass coordinates are fixed in the first
chart and affine with one omitted probability in the second.
-/

@[expose] public section
noncomputable section
namespace CQL.RegularParameters
open Folds Function Set

variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A parameterization in ambient coordinates, including its free payoff
factor. Positivity is imposed on every restored menu probability. -/
structure Regime (H : MenuSupport S) (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  raw : P → Raw H
  analytic : ∀ p, AnalyticAt ℝ raw p
  total : ∀ p, ∑ ω, (raw p).1 ω = 1
  pay : (Incidence H → ℝ) →L[ℝ] P
  add : ∀ p u, raw (p + pay u) = ((raw p).1,(raw p).2 + u)

def fixedRegime (m : PositiveSimplex (Menu H)) : Regime H (Incidence H → ℝ) where
  raw π := (m.val,π)
  analytic _ := analyticAt_const.prod analyticAt_id
  total _ := m.property.2
  pay := .id ℝ _
  add _ _ := rfl

def jointRegime (base : Menu H) : Regime H (ParameterCoordinates H) where
  raw p := (restoreSimplexCoordinates base p.1,p.2)
  analytic p := by
    refine AnalyticAt.prod (analyticAt_pi_iff.mpr fun ω => ?_) analyticAt_snd
    have hc (j) : AnalyticAt ℝ (fun q : ParameterCoordinates H => q.1 j) p :=
      (ContinuousLinearMap.proj j : (SimplexIndex (Menu H) → ℝ) →L[ℝ] ℝ).analyticAt
        p.1 |>.comp analyticAt_fst
    by_cases h : ω = base
    · simp only [restoreSimplexCoordinates,dite_eq_left h]
      exact analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun j _ => hc j)
    · simp only [restoreSimplexCoordinates,dite_eq_right h]
      exact hc _
  total p := sum_restoreSimplexCoordinates base p.1
  pay := .inr ℝ _ _
  add p u := by simp

namespace Regime
variable (r : Regime H P)

def domain : Set P := {p | ∀ ω, 0 < (r.raw p).1 ω}

def parameters {p : P} (hp : p ∈ r.domain) : Parameters H :=
  ⟨(r.raw p).1,hp,r.total p,(r.raw p).2⟩

def tree {p : P} (hp : p ∈ r.domain) : ReducedTree S := ⟨H,r.parameters hp⟩

theorem domain_open : IsOpen r.domain := by
  have hc : Continuous r.raw := continuous_iff_continuousAt.mpr fun p =>
    (r.analytic p).continuousAt
  have he : r.domain = ⋂ ω, {p | 0 < (r.raw p).1 ω} := by ext; simp [domain]
  rw [he]
  exact isOpen_iInter_of_finite fun ω => isOpen_lt continuous_const
    ((continuous_apply ω).comp hc.fst)

def ambientDomain : Set (P × Plane S) := r.domain ×ˢ {x | 0 < x.2}

def h (z : P × Plane S) : Valuation S := ambientEquation (r.raw z.1,z.2)

def manifold := level r.ambientDomain r.h

def shift : Valuation S →L[ℝ] P :=
  r.pay.comp (Regularity.lift H).toContinuousLinearMap

variable {p : P}

theorem slice (hp : p ∈ r.domain) :
    (fun x => r.h (p,x)) = equation (r.tree hp) := slice_eq (r.parameters hp)

theorem slice_sve (hp : p ∈ r.domain) (β : Sensitivity) (v : Valuation S) :
    r.h (p,v,(β:ℝ)) = 0 ↔ IsSVE (r.tree hp) β v := by
  rw [show r.h (p,v,(β:ℝ)) = equation (r.tree hp) (v,(β:ℝ)) from
    congrFun (r.slice hp) _,equation_iff]

theorem analytic_h (hp : p ∈ r.domain) (x : Plane S) :
    AnalyticAt ℝ r.h (p,x) := by
  have he : AnalyticAt ℝ ambientEquation (r.raw p,x) :=
    analytic_ambientEquation (r.parameters hp) x
  exact he.comp (f := fun z : P × Plane S => (r.raw z.1,z.2))
    (((r.analytic p).comp analyticAt_fst).prod analyticAt_snd)

theorem translate (hp : p ∈ r.domain) (x : Plane S) (c : Valuation S) :
    p + r.shift c ∈ r.domain ∧ r.h (p + r.shift c,x) = r.h (p,x) - c := by
  let θ : Parameters H := {r.parameters hp with payoff := (r.raw p).2 + Regularity.lift H c}
  have he : r.raw (p + r.shift c) = data θ :=
    r.add p (Regularity.lift H c)
  constructor
  · intro ω
    rw [he]
    exact hp ω
  · change ambientEquation (r.raw (p + r.shift c),x) =
      ambientEquation (data (r.parameters hp),x) - c
    rw [he,ambientEquation,ambientEquation,ambient_eq,ambient_eq]
    change x.1 - evaluate (Regularity.translate (r.tree hp) c) x = x.1 - evaluate (r.tree hp) x - c
    rw [evaluate,evaluate,Regularity.translate_assessment,sub_add_eq_sub_sub]

theorem parameter_onto (hp : p ∈ r.domain) (x : Plane S) :
    Surjective (fderiv ℝ (fun q => r.h (q,x)) p) :=
  shift_onto (j := r.shift) ((r.analytic_h hp x).differentiableAt.comp (f := fun q => (q,x)) p
    (hasFDerivAt_prodMk_left p x).differentiableAt) fun c => (r.translate hp x c).2

theorem payoff_onto (hp : p ∈ r.domain) (x : Plane S) :
    Surjective (fderiv ℝ (fun u => r.h (p + r.pay u,x)) 0) := by
  have hd : DifferentiableAt ℝ (fun u => (p + r.pay u,x)) 0 :=
    (r.pay.differentiableAt.const_add p).prodMk (differentiableAt_const x)
  have he : DifferentiableAt ℝ r.h (p + r.pay 0,x) := by
    rw [map_zero,add_zero]
    exact (r.analytic_h hp x).differentiableAt
  refine shift_onto (j := (Regularity.lift H).toContinuousLinearMap)
    (he.comp (f := fun u => (p + r.pay u,x)) 0 hd) ?_
  intro c
  rw [zero_add,map_zero,add_zero]
  exact (r.translate hp x c).2

theorem ambient_open : IsOpen r.ambientDomain :=
  r.domain_open.prod (isOpen_lt continuous_const continuous_snd)

theorem chart {z : P × Plane S} (hz : z ∈ r.manifold) :
    FlatChart r.ambientDomain r.h z := by
  let j := (ContinuousLinearMap.inl ℝ P (Plane S)).comp r.shift
  refine flatChart (j := j) r.ambient_open hz (fun y hy => r.analytic_h hy.1 y.2) ?_
  rintro ⟨p,x⟩ hp c
  have he := r.translate hp.1 x c
  change (p + r.shift c,x + 0) ∈ r.ambientDomain ∧
    r.h (p + r.shift c,x + 0) = r.h (p,x) - c
  rw [add_zero]
  exact ⟨⟨he.1,hp.2⟩,he.2⟩

theorem dimension [FiniteDimensional ℝ P] {z : P × Plane S} (hz : z ∈ r.manifold) :
    Module.finrank ℝ (tangent r.h z) = Module.finrank ℝ P + 1 := by
  have he := (r.chart hz).dimension
  apply Nat.add_left_cancel (n := Module.finrank ℝ (Valuation S))
  exact he.trans (by
    simp only [Valuation,Plane,Module.finrank_prod,Module.finrank_self]
    ac_rfl)

/-- The state and sensitivity blocks both enter the lifting equation. -/
theorem lift_iff (hp : p ∈ r.domain) (x : Plane S)
    (dp : P) (dv : Valuation S) (db : ℝ) :
    (dp,dv,db) ∈ tangent r.h (p,x) ↔
      fderiv ℝ (fun v => equation (r.tree hp) (v,x.2)) x.1 dv +
        db • deriv (fun b => equation (r.tree hp) (x.1,b)) x.2 =
          -fderiv ℝ (fun q => r.h (q,x)) p dp := by
  rw [lifting (r.analytic_h hp x).differentiableAt,r.slice hp,
    split_derivative (analytic_equation _ _).differentiableAt,fderiv_eq_smul_deriv]

theorem regular_iff (hp : p ∈ r.domain) (x : Plane S) :
    Surjective (projectionDerivative r.h (p,x)) ↔
      Surjective (fderiv ℝ (equation (r.tree hp)) x) := by
  rw [projection_iff (r.analytic_h hp x).differentiableAt (r.parameter_onto hp x),r.slice hp]

/-- Critical values of the parameter projection on the positive-sensitivity
manifold. No point of the boundary of the simplex is included. -/
def bad : Set P :=
  {p | ∃ x : Plane S, (p,x) ∈ r.manifold ∧ ¬ Surjective (projectionDerivative r.h (p,x))}

theorem bad_iff : p ∈ r.bad ↔ ∃ hp : p ∈ r.domain, ∃ (β : Sensitivity) (v : Valuation S),
    equation (r.tree hp) (v,(β:ℝ)) = 0 ∧
      ¬ Surjective (fderiv ℝ (equation (r.tree hp)) (v,(β:ℝ))) := by
  constructor
  · rintro ⟨⟨v,b⟩,⟨⟨hp,hb⟩,he⟩,hn⟩
    exact ⟨hp,⟨b,le_of_lt hb⟩,v,(congrFun (r.slice hp) _).symm.trans he,
      mt (r.regular_iff hp (v,b)).mpr hn⟩
  · rintro ⟨hp,β,v,he,hn⟩
    have hb : 0 < (β : ℝ) := lt_of_le_of_ne β.property fun h => by
      rw [← h] at hn
      exact hn (rank_zero _ _)
    exact ⟨(v,(β:ℝ)),⟨⟨hp,hb⟩,(congrFun (r.slice hp) _).trans he⟩,
      mt (r.regular_iff hp _).mp hn⟩

theorem outside (hp : p ∈ r.domain) (hg : Good (equation (r.tree hp))) : p ∉ r.bad := by
  rw [r.bad_iff]
  rintro ⟨_,β,v,he,hn⟩
  exact hn (good_rank hg (analytic_equation _ _) he)

end Regime

theorem fixed_domain (m : PositiveSimplex (Menu H)) :
    (fixedRegime m).domain = univ := eq_univ_of_forall fun _ => m.property.1

theorem joint_domain (base : Menu H) :
    (jointRegime base).domain = parameterChartDomain H := by
  ext p
  change (∀ ω, 0 < restoreSimplexCoordinates base p.1 ω) ↔ p ∈ parameterChartDomain H
  constructor
  · intro h
    let m : PositiveSimplex (Menu H) := ⟨_,h,sum_restoreSimplexCoordinates base p.1⟩
    have he := (simplexChart base m).property
    change simplexCoordinates base (restoreSimplexCoordinates base p.1) ∈
      simplexChartDomain (Menu H) at he
    rw [simplexCoordinates_restore] at he
    exact ⟨he,mem_univ _⟩
  · intro h
    exact ((simplexChart base).symm ⟨p.1,h.1⟩).property.1

theorem joint_coordinates (base : Menu H) (p : Parameters H) :
    (jointRegime base).raw (parameterCoordinates base p) = data p := by
  change (restoreSimplexCoordinates base (simplexCoordinates base p.mass),p.payoff) = _
  rw [restore_simplexCoordinates base p.mass p.sum_mass]
  rfl

end CQL.RegularParameters
