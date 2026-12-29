module

public import CQL.ExponentialGeometry.Rational
public import CQL.Equilibrium.ExpTerms

/-!
# An exponential equation for the entire graph

December 24, Main.ax (physical page 15) and Appendix B, lines 2824–2840.
The single equation below uses no division. Its domain has one nonnegative
base coordinate and unrestricted valuation coordinates.
-/

@[expose] public section
noncomputable section
namespace CQL.ExponentialGeometry
open MvPolynomial RealExp
variable {S : Type*}

/-- Total field division in the term language also has a graph given by
ordered-field conditions, including when a denominator vanishes. -/
theorem division_iff (a d r : ℝ) :
    r = a / d ↔ (d = 0 ∧ r = 0) ∨ (d ≠ 0 ∧ r * d = a) := by
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd, eq_div_iff hd]

theorem polynomial_term (p : MvPolynomial S ℝ) :
    Term (fun x : Domain S => eval (weights x.1 x.2) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact .parameter _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul ((Term.base.mul (.coord i)).exp)

variable [Fintype S] [DecidableEq S] (T : ReducedTree S)

def equation (x : Domain S) : ℝ :=
  ∑ i, (x.2 i * eval (weights x.1 x.2) (denominator T i) -
    eval (weights x.1 x.2) (numerator T i)) ^ 2

theorem equation_term : Term (equation T) := by
  unfold equation
  simp only [sq]
  apply Term.sum
  intro i _
  have h := ((Term.coord i).mul (polynomial_term (denominator T i))).sub
    (polynomial_term (numerator T i))
  exact h.mul h

theorem equation_zero (β : Sensitivity) (v : Valuation S) :
    equation T (β, v) = 0 ↔ IsSVE T β v := by
  rw [equation, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    IsSVE, assessment_eq, funext_iff]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, sub_eq_zero, rationalMap]
  apply forall_congr'
  intro i
  have hz : ∀ j, 0 < weights β v j := fun _ => Real.exp_pos _
  exact (eq_div_iff (denominator_pos T hz i).ne').symm

end CQL.ExponentialGeometry
