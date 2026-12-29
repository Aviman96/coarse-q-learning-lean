module

public import CQL.DistinctFolds.Differential
public import CQL.DistinctFolds.Sections
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The payoff gradient of fold sensitivity

At fixed state and sensitivity a one-incidence payoff change has
exactly its conditional weight as slope. In the equilibrium residual
this contribution has a minus sign. Applying a left nullvector to
the differentiated equilibrium equation gives the positive sign in
the numerator on December 24, lines 3094–3098.
-/

@[expose] public section
noncomputable section
namespace CQL.DistinctFolds
open Folds BlockDeterminants Filter Regularity
open scoped Matrix Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Coordinates H E} {q : E} {p : Parameters H}
    {β : Sensitivity} {v ℓ : Valuation S} {f : E → Plane S}

theorem assessment_incidence (p : Parameters H) (β : Sensitivity) (v : Valuation S)
    (e : Incidence H) (t : ℝ) :
    assessment ⟨H,{p with payoff := p.payoff + t • Pi.single e 1}⟩ β v =
      assessment ⟨H,p⟩ β v + t • Pi.single e.2.val
        (conditionalWeight ⟨H,p⟩ β v e.2.val e.1) := by
  obtain ⟨⟨j,τ⟩,rfl⟩ := (incidenceEquiv H).surjective e
  let T : ReducedTree S := ⟨H,p⟩
  let T' : ReducedTree S := ⟨H,{p with payoff := p.payoff + t • Pi.single (incidenceEquiv H ⟨j,τ⟩) 1}⟩
  funext i
  rw [Pi.add_apply,assessment_eq_weightedSum,assessment_eq_weightedSum,entry_sum,entry_sum]
  have hw (ω : Entry H i) : conditionalWeight T' β v i ω.val *
      payoff0 T' ω.val.val i =
      conditionalWeight T β v i ω.val * payoff0 T ω.val.val i +
        conditionalWeight T β v i ω.val *
          (t * (Pi.single (incidenceEquiv H ⟨j,τ⟩) 1 : Incidence H → ℝ)
            (incidenceEquiv H ⟨i,ω⟩)) := by
    rw [payoff0_of_mem T' ω.val.property ω.property,payoff0_of_mem T ω.val.property ω.property,
      ← mul_add]
    rfl
  change (∑ ω : Entry H i, conditionalWeight T' β v i ω.val * payoff0 T' ω.val.val i) =
    (∑ ω : Entry H i, conditionalWeight T β v i ω.val * payoff0 T ω.val.val i) +
      (t • Pi.single j (conditionalWeight T β v j τ.val) : Valuation S) i
  simp_rw [hw]
  rw [Finset.sum_add_distrib,add_right_inj]
  by_cases hi : i = j
  · subst i
    simp [Pi.single_apply, (incidenceEquiv H).injective.eq_iff, mul_comm t]
  simp [(incidenceEquiv H).injective.eq_iff,hi]

theorem residual_incidence (hq : Q.read q = data p) (e : Incidence H) (t : ℝ) :
    atChart Q (q + t • Q.axis e) (v,(β:ℝ)) =
    equation ⟨H,p⟩ (v,(β:ℝ)) -
      t • Pi.single e.2.val (conditionalWeight ⟨H,p⟩ β v e.2.val e.1) := by
  have he : Q.read (q + t • Q.axis e) = data {p with payoff := p.payoff + t • Pi.single e 1} := by
    rw [Q.move,hq]
    rfl
  rw [atChart_eq Q he,equation,equation,evaluate_at,evaluate_at,assessment_incidence,sub_add_eq_sub_sub]

theorem partial_incidence (hq : Q.read q = data p) (e : Incidence H) :
    fderiv ℝ (Function.uncurry (atChart Q)) (q,v,(β:ℝ)) (Q.axis e,0) =
      -Pi.single e.2.val (conditionalWeight ⟨H,p⟩ β v e.2.val e.1) := by
  let x : Plane S := (v,(β:ℝ))
  have hd : HasDerivAt (fun t : ℝ => q + t • Q.axis e) (Q.axis e) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (Q.axis e)).const_add q
  have h := (analytic_atChart Q hq x).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0:ℝ) (show HasDerivAt (fun t : ℝ => (q + t • Q.axis e,x)) (Q.axis e,0) 0 from
      hd.prodMk (hasDerivAt_const _ x)) (by simp)
  have he : HasDerivAt (fun t : ℝ => atChart Q (q + t • Q.axis e) x)
      (-Pi.single e.2.val (conditionalWeight ⟨H,p⟩ β v e.2.val e.1)) 0 := by
    simp only [x,residual_incidence hq]
    simpa using! (hasDerivAt_const (0:ℝ) (equation ⟨H,p⟩ (v,(β:ℝ)))).fun_sub
      ((hasDerivAt_id' (0:ℝ)).smul_const
        (Pi.single e.2.val (conditionalWeight ⟨H,p⟩ β v e.2.val e.1) : Valuation S))
  exact h.unique he

theorem Branch.response (h : Branch Q q (v,(β:ℝ)) f) (hq : Q.read q = data p)
    (e : Incidence H) :
    fderiv ℝ (equation ⟨H,p⟩) (v,(β:ℝ)) (fderiv ℝ f q (Q.axis e)) =
      Pi.single e.2.val (conditionalWeight ⟨H,p⟩ β v e.2.val e.1) := by
  let x : Plane S := (v,(β:ℝ))
  let D := fderiv ℝ (Function.uncurry (atChart Q)) (q,x)
  have hd : HasFDerivAt (Function.uncurry (atChart Q)) D (q,x) :=
    (analytic_atChart Q hq x).differentiableAt.hasFDerivAt
  have he : ∀ u, D (0,u) = fderiv ℝ (equation ⟨H,p⟩) x u := by
    have hh := hd.comp (f := fun y : Plane S => (q,y)) x (hasFDerivAt_prodMk_right q x)
    change HasFDerivAt (atChart Q q) _ x at hh
    rw [atChart_eq Q hq] at hh
    rw [hh.fderiv]
    intro u
    rfl
  have hd' : HasFDerivAt (Function.uncurry (atChart Q)) D (q,f q) := by rw [h.center]; exact hd
  have hh := hd'.comp (f := fun u => (u,f u)) q
    ((hasFDerivAt_id q).prodMk h.analytic.differentiableAt.hasFDerivAt)
  have hz : (fun u => atChart Q u (f u)) =ᶠ[𝓝 q] fun _ => 0 :=
    h.realizes.mono fun _ hu => congrArg Prod.fst hu
  have hm : D (Q.axis e,fderiv ℝ f q (Q.axis e)) = 0 :=
    DFunLike.congr_fun (hh.unique ((hasFDerivAt_const (0 : Valuation S) q).congr_of_eventuallyEq hz))
      (Q.axis e)
  have ha (d : E) (u : Plane S) : (d,u) = (d,0) + (0,u) := by simp
  rw [ha,map_add,he] at hm
  have hf : D (Q.axis e,0) =
      -Pi.single e.2.val (conditionalWeight ⟨H,p⟩ β v e.2.val e.1) := partial_incidence hq e
  rw [hf,neg_add_eq_zero] at hm
  exact hm.symm

def height (f : E → Plane S) (q : E) := (f q).2

def payoffGradient (Q : Coordinates H E) (f : E → Plane S) (q : E) (e : Incidence H) :=
  fderiv ℝ (height f) q (Q.axis e)

theorem Branch.gradient (h : Branch Q q (v,(β:ℝ)) f) (hq : Q.read q = data p)
    (hℓ : LeftNull ⟨H,p⟩ β v ℓ) (hn : ℓ ≠ 0) (e : Incidence H) :
    payoffGradient Q f q e =
      ℓ e.2.val * conditionalWeight ⟨H,p⟩ β v e.2.val e.1 / (ℓ ⬝ᵥ column ⟨H,p⟩ β v) := by
  have hj : DistinctFolds.simple ⟨H,p⟩ β v := by
    have he := h.simple.self_of_nhds.2
    rw [atChart_eq Q hq,h.center] at he
    exact he
  have he := hℓ.pair (fderiv ℝ f q (Q.axis e))
  rw [h.response hq,dotProduct_single] at he
  have hh := h.analytic.differentiableAt.hasFDerivAt.snd
  change HasFDerivAt (height f) _ q at hh
  rw [payoffGradient,hh.fderiv,eq_div_iff (hℓ.nonzero hj hn)]
  exact he.symm

end CQL.DistinctFolds
