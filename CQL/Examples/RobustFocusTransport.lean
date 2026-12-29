module

public import CQL.Examples.RobustFocusDerivative
public import CQL.Dynamics.LocalSpectrum
public import CQL.Dynamics.RelativeJointDynamics

/-!
# Transport of the planar spectrum to the visit-count field

December 24, E.2(i), line 5497, and Main Theorem 7(i), line 1027. In
valuation coordinates the assessment factors through the two binary
shares. Reversing the factors gives the map on the reduced plane.
The rectangular characteristic polynomial identity accounts for the
one additional valuation direction. A.7 accounts for the relative
frequency tangent.
-/

@[expose] public section

noncomputable section

open Polynomial Module

namespace CQL.Cycling.Robust

private theorem shifted_charpoly {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : Module.End ℝ E) :
    (L - 1).charpoly = L.charpoly.comp (X + 1) := by
  simpa only [one_smul, map_one] using LinearMap.charpoly_sub_smul L 1

/-- The extra root in dimension three is −1 after both drifts subtract
the identity. This comparison does not require invertibility. -/
theorem reversed_charpoly (D : (ℝ × ℝ) →ₗ[ℝ] Valuation Classes)
    (Q : Valuation Classes →ₗ[ℝ] (ℝ × ℝ)) :
    (D.comp Q - 1).charpoly = (Q.comp D - 1).charpoly * (X + 1) := by
  let b := Basis.finTwoProd ℝ
  let e := Pi.basisFun ℝ Classes
  have he : (D.comp Q).charpoly = X * (Q.comp D).charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ e, ← LinearMap.charpoly_toMatrix _ b,
      LinearMap.toMatrix_comp e b e, LinearMap.toMatrix_comp b e b,
      Matrix.charpoly_mul_comm_of_le _ _ (by simp [Classes])]
    simp [Classes]
  rw [shifted_charpoly, shifted_charpoly, he, mul_comp, X_comp, mul_comm]

namespace Θ

variable (θ : Θ) {β : Sensitivity} {V : Valuation Classes}

theorem normalized_charpoly (hV : IsSVE θ.tree β V) :
    (fderiv ℝ (normalizedDrift θ.tree β) V).toLinearMap.charpoly =
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap.charpoly * (Polynomial.X + 1) := by
  rw [(θ.hasFDerivAt_normalized β V).fderiv,
    (θ.hasFDerivAt_field (θ.zero_of_sve hV)).fderiv]
  exact reversed_charpoly (θ.valueDerivative (shares β V)).toLinearMap
    (shareDerivative β (shares β V)).toLinearMap

theorem normalized_roots (hV : IsSVE θ.tree β V) :
    complexCharacteristicRoots (fderiv ℝ (normalizedDrift θ.tree β) V).toLinearMap =
      complexCharacteristicRoots (fderiv ℝ (θ.field β) (shares β V)).toLinearMap + {-1} := by
  have hx : (Polynomial.X + 1 : Polynomial ℝ) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ℝ)
  have hr : (Polynomial.X + 1 : Polynomial ℝ).aroots ℂ = {-1} := by
    rw [aroots_def, Polynomial.map_add, map_X, Polynomial.map_one, ← C_1, roots_X_add_C]
  rw [complexCharacteristicRoots, θ.normalized_charpoly hV,
    aroots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero hx), hr]
  rfl

/-- Algebraic multiplicities for the actual five-dimensional drift on
the simplex chart at the lifted SVE. -/
theorem joint_roots (hV : IsSVE θ.tree β V) :
    complexCharacteristicRoots (fderiv ℝ
      (relativeJointDrift θ.tree β (V, propensity θ.tree β V)) 0).toLinearMap =
      complexCharacteristicRoots (fderiv ℝ (θ.field β) (shares β V)).toLinearMap +
        Multiset.replicate 3 (-1) := by
  rw [fderiv_relativeJointDrift θ.tree β V hV, jointTangentJacobian_complexRoots,
    ← fderiv_normalizedDrift_eq_normalizedJacobian, θ.normalized_roots hV, add_assoc]
  rfl

end Θ

end CQL.Cycling.Robust
