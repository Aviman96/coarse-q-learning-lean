module

public import CQL.Core.Equilibrium
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A single rational assessment map for a reduced tree

December 24, Main.ax (physical page 15) and (B.1), (B.2), (B.6)
(physical pages 60 and 62). For each class cancel its positive weight
and clear the menu sums in the two conditional totals. The resulting
polynomials depend only on the tree.
-/

@[expose] public section
noncomputable section
namespace CQL.ExponentialGeometry
open MvPolynomial
variable {S : Type*}

def weights (β : Sensitivity) (v : Valuation S) : S → ℝ :=
  fun i => Real.exp ((β : ℝ) * v i)

def menuSum (ω : Finset S) : MvPolynomial S ℝ := ∑ j ∈ ω, X j

theorem eval_menuSum (z : S → ℝ) (ω : Finset S) :
    eval z (menuSum ω) = ∑ j ∈ ω, z j := by
  simp only [menuSum, map_sum, eval_X]

variable [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- The factor left for menu ω when its sum is removed from the common product. -/
def contribution (i : S) (ω : Menu T.support) : MvPolynomial S ℝ :=
  C (T.parameters.mass ω) * ∏ ν ∈ (menusFor T.support i).erase ω, menuSum ν.val

def numerator (i : S) : MvPolynomial S ℝ :=
  ∑ ω ∈ menusFor T.support i, contribution T i ω * C (payoff0 T ω.val i)

def denominator (i : S) : MvPolynomial S ℝ :=
  ∑ ω ∈ menusFor T.support i, contribution T i ω

/-- Only the restriction of this function to the positive orthant is needed. -/
def rationalMap (z : S → ℝ) : Valuation S :=
  fun i => eval z (numerator T i) / eval z (denominator T i)

/-- Every factor is positive. For a class occurring in a single menu the
product in its sole summand is empty and hence one. -/
theorem denominator_pos {z : S → ℝ} (hz : ∀ i, 0 < z i) (i : S) :
    0 < eval z (denominator T i) := by
  rw [denominator, map_sum]
  refine Finset.sum_pos (fun ω _ => ?_) (menusFor_nonempty T.support i)
  rw [contribution, map_mul, eval_C, map_prod]
  refine mul_pos (T.parameters.mass_pos ω) (Finset.prod_pos fun ν _ => ?_)
  rw [eval_menuSum]
  exact Finset.sum_pos (fun j _ => hz j) (T.support.menu_ne ν.val ν.property)

variable (β : Sensitivity) (v : Valuation S)

private theorem clear_menu (i : S) (ω : Menu T.support) (hω : ω ∈ menusFor T.support i) :
    T.parameters.mass ω * logit β v ω.val i *
      (∏ ν ∈ menusFor T.support i, logitDenom β v ν.val) =
      eval (weights β v) (contribution T i ω) * weights β v i := by
  rw [logit_of_mem β v (mem_menusFor.mp hω), ← Finset.mul_prod_erase _ _ hω,
    contribution, map_mul, eval_C, map_prod]
  have h (ν : Menu T.support) :
      eval (weights β v) (menuSum ν.val) = logitDenom β v ν.val :=
    eval_menuSum _ _
  simp only [h]
  rw [← mul_assoc, mul_assoc (T.parameters.mass ω),
    div_mul_cancel₀ _ (denom_pos β v (T.support.menu_ne ω.val ω.property)).ne',
    mul_right_comm]
  rfl

/-- Identity for every valuation, before imposing any equilibrium equation. -/
theorem assessment_eq : assessment T β v = rationalMap T (weights β v) := by
  funext i
  let d := ∏ ν ∈ menusFor T.support i, logitDenom β v ν.val
  have hd : 0 < d :=
    Finset.prod_pos fun ν _ => denom_pos β v (T.support.menu_ne ν.val ν.property)
  have hp : propensity T β v i * d = eval (weights β v) (denominator T i) * weights β v i := by
    rw [propensity, selectionMass, denominator, map_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl (clear_menu T β v i)
  have hr : rewardMass T β v i * d = eval (weights β v) (numerator T i) * weights β v i := by
    rw [rewardMass, profileRewardMass, numerator, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [map_mul, eval_C, mul_right_comm, mul_right_comm _ (payoff0 T ω.val i)]
    exact congrArg (· * payoff0 T ω.val i) (clear_menu T β v i ω hω)
  rw [assessment, ← mul_div_mul_right _ _ hd.ne', hr, hp]
  exact mul_div_mul_right _ _ (Real.exp_pos _).ne'

/-- Both equations in (B.6), including the degenerate scaling at zero. -/
theorem rational_equations :
    IsSVE T β v ↔
      v = rationalMap T (weights β v) ∧
      (fun i => (β : ℝ) * v i) = fun i => (β : ℝ) * rationalMap T (weights β v) i := by
  rw [IsSVE, assessment_eq]
  exact ⟨fun h => ⟨h, congrArg (fun w : Valuation S => fun i => (β : ℝ) * w i) h⟩, And.left⟩

end CQL.ExponentialGeometry
