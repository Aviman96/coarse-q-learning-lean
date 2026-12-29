module

public import CQL.FoldIndex.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The conditional menu distribution under a tilt

Every term of a class's observation probability is multiplied by
the same strictly positive factor. The reward contribution has the
same multiplier because the incidence payoffs are unchanged.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (t : ℝ) (i : S)

def factor : ℝ :=
  Real.exp ((β:ℝ) * v i) / (normalizer T β v t * Real.exp (t * v i))

theorem factor_pos : 0 < factor T β v t i :=
  div_pos (Real.exp_pos _) (mul_pos (normalizer_pos T β v t) (Real.exp_pos _))

theorem tilted_term (ω : Menu T.support) (hi : i ∈ ω.val) :
    (tilted T β v t).val ω * logit β v ω.val i =
      factor T β v t i * (T.parameters.mass ω * logit 1 (t • v) ω.val i) := by
  change tilt T β v t ω / normalizer T β v t * logit β v ω.val i = _
  rw [tilt,logit_of_mem _ _ hi,logit_of_mem _ _ hi,← part_at T β v ω,
    Pi.smul_apply,smul_eq_mul,NNReal.coe_one,one_mul]
  change _ = factor T β v t i * (T.parameters.mass ω * (Real.exp (t * v i) / part T v t ω))
  unfold factor
  have ha := (part_pos T v β ω).ne'
  have hb := (part_pos T v t ω).ne'
  have hc := (normalizer_pos T β v t).ne'
  field_simp

theorem tilted_propensity :
    propensity (varyMass T (tilted T β v t)) β v i =
      factor T β v t i * propensity T 1 (t • v) i := by
  change (∑ ω ∈ menusFor T.support i, (tilted T β v t).val ω * logit β v ω.val i) =
    _ * ∑ ω ∈ menusFor T.support i, T.parameters.mass ω * logit 1 (t • v) ω.val i
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω hω => tilted_term T β v t i ω (mem_menusFor.mp hω)

theorem tilted_reward :
    rewardMass (varyMass T (tilted T β v t)) β v i =
      factor T β v t i * rewardMass T 1 (t • v) i := by
  change (∑ ω ∈ menusFor T.support i, (tilted T β v t).val ω * logit β v ω.val i *
    payoff0 T ω.val i) =
    _ * ∑ ω ∈ menusFor T.support i, T.parameters.mass ω * logit 1 (t • v) ω.val i *
      payoff0 T ω.val i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  rw [tilted_term T β v t i ω (mem_menusFor.mp hω),mul_assoc]

theorem tilted_match :
    evaluate (varyMass T (tilted T β v t)) (v,(β:ℝ)) = evaluate T (v,t) := by
  rw [evaluate_at]
  funext s
  change rewardMass (varyMass T (tilted T β v t)) β v s /
    propensity (varyMass T (tilted T β v t)) β v s =
    rewardMass T 1 (t • v) s / propensity T 1 (t • v) s
  rw [tilted_propensity,tilted_reward,mul_div_mul_left _ _ (factor_pos T β v t s).ne']

end CQL.FoldIndex
