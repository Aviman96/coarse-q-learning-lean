module

public import CQL.CorankOne.Moments
import Mathlib.Tactic.Ring

/-! # Exact clearing of the reweighted valuation equation -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Set Filter FoldIndex
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

theorem residual_sum (T : ReducedTree S) (β : Sensitivity) (x : Valuation S) (s : S) :
    Regularity.residual T β x s = ∑ m ∈ menusFor T.support s,
      conditionalWeight T β x s m * (x s - payoff0 T m.val s) := by
  simp only [Regularity.residual,Pi.sub_apply,assessment_eq_weightedSum,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,sum_conditionalWeight,one_mul]

theorem mass_equation (a : Menu T.support → ℝ) (t : ℝ)
    (ht : (massPath T a t).val = weights T a t) {x : Valuation S}
    (hx : IsSVE (varyMass T (massPath T a t)) β x) :
    family (Regularity.residual T β) (fun w => moment T β w (centered T a)) (x,t) = 0 := by
  funext s
  have he := assessment_mul_propensity (varyMass T (massPath T a t)) β x s
  rw [← show x s = assessment (varyMass T (massPath T a t)) β x s from congrFun hx s] at he
  change x s * (∑ m ∈ menusFor T.support s, (massPath T a t).val m * logit β x m.val s) =
    ∑ m ∈ menusFor T.support s, (massPath T a t).val m * logit β x m.val s * payoff0 T m.val s at he
  rw [ht,Finset.mul_sum] at he
  have hz := sub_eq_zero.mpr he
  rw [← Finset.sum_sub_distrib] at hz
  change Regularity.residual T β x s + t * moment T β x (centered T a) s = 0
  rw [residual_sum,moment_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Eq.trans _ (show (∑ m ∈ menusFor T.support s, (x s * (weights T a t m *
      logit β x m.val s) - weights T a t m * logit β x m.val s * payoff0 T m.val s)) /
      propensity T β x s = 0 from by rw [hz,zero_div])
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  unfold weights conditionalWeight
  ring

theorem mass_persistence (h : MassEssential T β v) (a : Menu T.support → ℝ) :
    Persists (family (Regularity.residual T β) (fun w => moment T β w (centered T a))) (v,0) := by
  intro U hu
  filter_upwards [massPath_near T a,(massPath_tendsto T a).eventually (h U hu)] with t ht he
  obtain ⟨x,hx,hx'⟩ := he
  exact ⟨x,hx,mass_equation a t ht hx'⟩

theorem mass_unit (hv : IsSVE T β v) (hd : corank T β v ≤ 1) (h : MassEssential T β v) :
    Degree.equilibriumIndex T β v = 1 ∨ Degree.equilibriumIndex T β v = -1 := by
  apply criterion hv hd
  intro b hb
  let a := menuMean T β v b
  refine ⟨_,moment_smooth T β (centered T a),?_,mass_persistence h a⟩
  rw [moment_centered T β v hv,derivative_mean T β v hv]
  exact transverse_assessment T β v hb

end CQL.CorankOne
