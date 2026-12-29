module

public import CQL.FoldIndex.Sensitivity
import Mathlib.Analysis.Analytic.Constructions

/-!
# Removing a fold with payoff changes alone

Only classwise shifts of incidence payoffs are used. At the reference
valuation the shift exactly reproduces the effect of a sensitivity change.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

def increment (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (t : ℝ) :=
  evaluate T (v,t) - evaluate T (v,(β:ℝ))

def shift (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (t : ℝ) :=
  act (increment T β v t) 1 T.parameters.payoff

theorem shift_at (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    shift T β v β = T.parameters.payoff := by
  funext i
  simp [shift,act,increment]

theorem analytic_shift (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (t : ℝ) :
    AnalyticAt ℝ (shift T β v) t := by
  have hc : AnalyticAt ℝ (increment T β v) t :=
    ((analytic_evaluate T (v,t)).comp (f := fun s : ℝ => (v,s))
      (analyticAt_const.prod analyticAt_id)).sub analyticAt_const
  apply analyticAt_pi_iff.mpr
  intro i
  exact analyticAt_const.add (analyticAt_pi_iff.mp hc i.2.val)

theorem shift_match (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (t : ℝ) :
    evaluate (varyPayoff T (shift T β v t)) (v,(β:ℝ)) = evaluate T (v,t) := by
  change evaluate (changePayoff T (increment T β v t) 1) (v,(β:ℝ)) = _
  rw [evaluate_at,changePayoff_assessment,one_mul,increment,evaluate_at,add_comm,sub_add_cancel]

theorem payoff_removes (h : MorseGraph T) (hv : IsSVE T β v) (hn : ¬ RegularAt T β v) :
    ¬ PayoffEssential T β v := by
  intro hp
  let P (t : ℝ) : Parameters T.support := {T.parameters with payoff := shift T β v t}
  have ha : AnalyticAt ℝ (data ∘ P) (β:ℝ) :=
    analyticAt_const.prod (analytic_shift T β v _)
  have he : varyPayoff T (shift T β v β) = T := by rw [shift_at]; rfl
  apply path_test h hv hn (fun t => varyPayoff T (shift T β v t)) he
    (analytic_along P _ ha β) (shift_match T β v)
  have ht := (analytic_shift T β v (β:ℝ)).continuousAt.tendsto
  rw [shift_at] at ht
  exact fun U hu => ht.eventually (hp U hu)

theorem payoff_iff (h : MorseGraph T) (hv : IsSVE T β v) :
    PayoffEssential T β v ↔ RegularAt T β v :=
  ⟨fun hp => Classical.byContradiction fun hn => payoff_removes h hv hn hp,
    fun hr => ((joint_iff h hv).mpr hr).payoff⟩

end CQL.FoldIndex
