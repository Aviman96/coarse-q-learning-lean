module

public import CQL.Equilibrium.ScaledRelative
public import CQL.Equilibrium.ScaledDerivative
public import CQL.Dynamics.LocalSpectrum
public import CQL.Dynamics.RelativeJointDynamics

/-!
# The relative block and the remaining valuation root

The rectangular product comparison keeps algebraic multiplicities.
Adding the two share coordinates on the relative simplex introduces
exactly two further roots at minus one.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled

open Polynomial

private theorem shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : Module.End ℝ E) :
    (L - 1).charpoly = L.charpoly.comp (X + 1) := by
  simpa only [one_smul, map_one] using LinearMap.charpoly_sub_smul L 1

theorem relative_poly (A : Module.End ℝ Three) (h : A 1 = 0) (b : ℝ) :
    (b • A - 1).charpoly = (b • relative A - 1).charpoly * (X + 1) := by
  let D := b • A.comp incl
  have he : b • A = D.comp quot := by
    apply LinearMap.ext
    intro v
    funext i
    change b * A v i = b * A (incl (quot v)) i
    rw [reduce A h]
  let e := Pi.basisFun ℝ (Fin 3)
  let f := Pi.basisFun ℝ (Fin 2)
  have hc : (D.comp quot).charpoly = X * (quot.comp D).charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ e, ← LinearMap.charpoly_toMatrix _ f,
      LinearMap.toMatrix_comp e f e, LinearMap.toMatrix_comp f e f,
      Matrix.charpoly_mul_comm_of_le _ _ (by simp)]
    simp
  have hm : (quot.comp D - 1).charpoly = (b • relative A - 1).charpoly := by
    rw [← LinearMap.charpoly_toMatrix _ f]
    change (LinearMap.toMatrix' (quot.comp D - 1)).charpoly = _
    have hd : quot.comp D = b • quot.comp (A.comp incl) := by
      ext v i
      simp [D]
    rw [hd,map_sub,map_smul,LinearMap.toMatrix'_one]
    rfl
  rw [he,← hm,shift,shift,hc,mul_comp,X_comp,mul_comm]

variable {H : MenuSupport (Fin 3)}

theorem relative_roots (p : Parameters H) (y : Three) {β : Sensitivity} (hβ : 0 < (β : ℝ)) :
    complexCharacteristicRoots (normalizedJacobian (plant p) β (value 2 (β : ℝ)⁻¹ y)) =
      ((β : ℝ) • plane p y - 1).charpoly.aroots ℂ + {-1} := by
  let A := (fderiv ℝ (assessment (plant p) 1) y).toLinearMap
  have he : normalizedJacobian (plant p) β (value 2 (β : ℝ)⁻¹ y) = (β : ℝ) • A - 1 := by
    rw [normalizedJacobian,scaled_derivative _ _ _ hβ]
    rfl
  have hx : (X + 1 : Polynomial ℝ) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ℝ)
  have hr : (X + 1 : Polynomial ℝ).aroots ℂ = {-1} := by
    rw [aroots_def, Polynomial.map_add, map_X, Polynomial.map_one, ← C_1, roots_X_add_C]
  rw [he,complexCharacteristicRoots,relative_poly A (fderiv_assessment_one _ _ _),
    aroots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero hx),hr]
  rfl

end CQL.Scaled
