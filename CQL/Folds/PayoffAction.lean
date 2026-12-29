module

public import CQL.Folds.Fibers
public import CQL.Equilibrium.ClassShift
public import CQL.Equilibrium.ScaledAlgebraic
public import CQL.Equilibrium.ContinuationEquation

/-!
# Affine payoff action by class

The action preserves the menu masses. Each row has its own shift and
scale. All payoffs in the row, including singleton incidences, change
by that same affine function.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

def act (c l : Valuation S) (π : Incidence H → ℝ) (i : Incidence H) :=
  l i.2.val * π i + c i.2.val

def changePayoff (T : ReducedTree S) (c l : Valuation S) : ReducedTree S :=
  ⟨T.support,{T.parameters with payoff := act c l T.parameters.payoff}⟩

theorem changePayoff_assessment (T : ReducedTree S) (c l : Valuation S)
    (β : Sensitivity) (v : Valuation S) :
    assessment (changePayoff T c l) β v = l * assessment T β v + c := by
  funext i
  rw [Pi.add_apply,Pi.mul_apply,assessment_eq_weightedSum,assessment_eq_weightedSum]
  calc
    _ = ∑ ω ∈ menusFor T.support i, conditionalWeight T β v i ω *
        (l i * payoff0 T ω.val i + c i) := by
      apply Finset.sum_congr rfl
      intro ω hω
      have h := mem_menusFor.mp hω
      rw [payoff0_of_mem (changePayoff T c l) ω.property h,payoff0_of_mem T ω.property h]
      rfl
    _ = _ := by
      simp only [mul_add,mul_left_comm (conditionalWeight T β v i _) (l i),
        Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_conditionalWeight,one_mul]

def evaluate (T : ReducedTree S) (x : Plane S) : Valuation S :=
  assessment T 1 (x.2 • x.1)

def equation (T : ReducedTree S) (x : Plane S) : Valuation S :=
  x.1 - evaluate T x

theorem equation_act (T : ReducedTree S) (c l : Valuation S) :
    equation (changePayoff T c l) = residual (evaluate T) c l := by
  funext x
  exact congrArg (x.1 - ·) (changePayoff_assessment T c l 1 (x.2 • x.1))

theorem evaluate_at (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    evaluate T (v,(β : ℝ)) = assessment T β v := ExpTangent.recover_scaled T β v

theorem equation_iff (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) :
    equation T (v,(β : ℝ)) = 0 ↔ IsSVE T β v := by
  rw [equation,evaluate_at,sub_eq_zero,IsSVE,eq_comm]

end CQL.Folds
