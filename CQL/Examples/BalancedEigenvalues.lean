module

public import CQL.Examples.BalancedTable
public import CQL.Equilibrium.BalancedUnique
public import CQL.Dynamics.BalancedMatrix
public import CQL.Dynamics.BalancedNormalized
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The spectrum of the unequal-mass example

December 24, Appendix I.1, physical p. 149, lines 9481–9493.
Characteristic roots are counted with algebraic multiplicity, including
the triple root at zero sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.Examples.BalancedExample

open Matrix Polynomial

theorem jacobian (β : Sensitivity) :
    LinearMap.toMatrix' (normalizedJacobian tree β 0) =
      !![-1, -(β : ℝ)/42, (β : ℝ)/42;
          (β : ℝ)/16, -1, -(β : ℝ)/16;
          -(β : ℝ)/54, (β : ℝ)/54, -1] := by
  obtain ⟨f,g,h⟩ := edges
  change LinearMap.toMatrix' (normalizedJacobian tree β (fun _ => 0)) = _
  rw [balanced.normalized_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Balanced.weighted,availability_eq,
    BalancedExample.diagonal,binary.skew 0 1,binary.skew 0 2,binary.skew 1 2,f,g,h,Matrix.one_apply]
  all_goals ring

theorem charpoly (β : Sensitivity) :
    (normalizedJacobian tree β 0).charpoly.map (algebraMap ℝ ℂ) =
      (X - C (-1 : ℂ)) * ((X - C (-1 + Complex.I * (β : ℝ) / 18)) *
        (X - C (-1 - Complex.I * (β : ℝ) / 18))) := by
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ (Fin 3)),LinearMap.toMatrix_eq_toMatrix',
    jacobian,Matrix.charpoly,Matrix.det_fin_three]
  apply Polynomial.funext
  intro z
  norm_num [Matrix.charmatrix_apply,Matrix.diagonal_apply]
  linear_combination ((((β : ℝ) : ℂ) / 18)^2 * (z+1)) * Complex.I_sq

theorem roots (β : Sensitivity) :
    complexCharacteristicRoots (normalizedJacobian tree β 0) =
      {(-1 : ℂ), -1 + Complex.I * (β : ℝ) / 18, -1 - Complex.I * (β : ℝ) / 18} := by
  rw [complexCharacteristicRoots,aroots_def,BalancedExample.charpoly,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _)
      (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C,roots_X_sub_C,roots_X_sub_C]
  rfl

/-- The equilibrium is unique and locally exponentially stable for every
finite sensitivity. -/
theorem equilibrium (β : Sensitivity) :
    (∀ v, IsSVE tree β v ↔ v = 0) ∧
    LocallyExponentiallyStable Set.univ (IsNormalizedTrajectoryOn tree β) 0 ∧
    complexCharacteristicRoots (normalizedJacobian tree β 0) =
      {(-1 : ℂ), -1 + Complex.I * (β : ℝ) / 18, -1 - Complex.I * (β : ℝ) / 18} :=
  ⟨balanced.isSVE_iff β,balanced.normalized_local β,BalancedExample.roots β⟩

end CQL.Examples.BalancedExample
