module

public import CQL.Equilibrium.TiedDerivative
public import CQL.Equilibrium.UniformEstimates

/-! December 24, Appendix B.5, (B.11)–(B.13), physical pp. 68–69.
Converting a weight estimate to a payoff estimate needs only the focal payoff range. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The probability restricted to the entire closest set is normalized. -/
theorem sum_closestMenuWeight (T : ReducedTree S) (u : Valuation S) (s : S) :
    ∑ ω ∈ menusFor T.support s, closestMenuWeight T u s ω = 1 := by
  unfold closestMenuWeight
  rw [sum_on_closestMenus, ← Finset.sum_div]
  exact div_self (closestMass_pos T u s).ne'

/-- The assessment error is bounded by the focal payoff range times the sum of
absolute weight errors. Neither valuation needs to lie in the payoff box. -/
theorem assessment_error_le_weight_error_mul_span (T : ReducedTree S) (β : Sensitivity)
    (v u : Valuation S) (s : S) :
    |assessment T β v s - closestAssessment T u s| ≤
      (∑ ω ∈ menusFor T.support s,
        |conditionalWeight T β v s ω - closestMenuWeight T u s ω|) *
          (payoffMax T s - payoffMin T s) := by
  have centered : (∑ ω ∈ menusFor T.support s,
      (conditionalWeight T β v s ω - closestMenuWeight T u s ω) *
        (payoff0 T ω.val s - assessment T β v s)) =
      assessment T β v s - closestAssessment T u s := by
    simp only [sub_mul, Finset.sum_sub_distrib, sum_conditionalWeight_payoff_sub_assessment]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_closestMenuWeight,
      ← closestAssessment_eq_weightedSum, one_mul, zero_sub, neg_sub]
  rw [← centered, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω hw => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_payoff_sub_assessment_le_span T β v s ω hw) (abs_nonneg _)

end CQL
