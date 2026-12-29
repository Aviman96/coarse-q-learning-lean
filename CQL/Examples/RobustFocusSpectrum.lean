module

public import CQL.Examples.RobustFocusBounds
public import CQL.Examples.RobustFocusTransport
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unstable focus and both higher-dimensional spectra

December 24, E.2, step 4, and Main Theorem 7(i). The two roots retain
a strictly positive lower bound on their real parts throughout the
common parameter and sensitivity range. Each multiset below is for
the Fréchet derivative of the indicated nonlinear field.
-/

@[expose] public section

noncomputable section

open Polynomial Module
open scoped ComplexConjugate

namespace CQL.Cycling.Robust

/-- Member of the conjugate pair with positive imaginary part. -/
def focusRoot (β : Sensitivity) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ⟨(β : ℝ) * M.trace / 2 - 1, (β : ℝ) * Real.sqrt (4 * M.det - M.trace^2) / 2⟩

section Algebra

variable {β : Sensitivity} {M : Matrix (Fin 2) (Fin 2) ℝ}

theorem FocusBounds.root_parts (h : FocusBounds M) (hβ : (40 : ℝ) ≤ β) :
    3 < (focusRoot β M).re ∧ 0 < (focusRoot β M).im := by
  have hp : 0 < (β : ℝ) := by linarith
  constructor
  · change 3 < (β : ℝ) * M.trace / 2 - 1
    linarith [mul_lt_mul_of_pos_left h.trace hp]
  · have hs : 0 < 4 * M.det - M.trace^2 := by linarith [h.discr]
    exact div_pos (mul_pos hp (Real.sqrt_pos.mpr hs)) (by norm_num)

private theorem focus_sum (β : Sensitivity) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    focusRoot β M + conj (focusRoot β M) =
      (((β : ℝ) * M.trace - 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [focusRoot]
  ring

private theorem focus_product (β : Sensitivity) (h : FocusBounds M) :
    focusRoot β M * conj (focusRoot β M) =
      (((β : ℝ)^2 * M.det - (β : ℝ) * M.trace + 1 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, focusRoot]
    linear_combination ((β : ℝ)^2 / 4) *
      (Real.sq_sqrt (show 0 ≤ 4*M.det - M.trace^2 by linarith [h.discr]))
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im, focusRoot]
    ring

private theorem focus_charpoly (β : Sensitivity) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ((β : ℝ) • M - 1).charpoly =
      X^2 - C ((β : ℝ)*M.trace - 2)*X + C ((β : ℝ)^2*M.det - (β : ℝ)*M.trace + 1) := by
  have ht : ((β : ℝ) • M - 1).trace = (β : ℝ)*M.trace - 2 := by
    simp [Matrix.trace, Fin.sum_univ_two]
    ring
  have hd : ((β : ℝ) • M - 1).det = (β : ℝ)^2*M.det - (β : ℝ)*M.trace + 1 := by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
    ring
  rw [Matrix.charpoly_fin_two, ht, hd]

theorem FocusBounds.roots (h : FocusBounds M) (β : Sensitivity) :
    ((β : ℝ) • M - 1).charpoly.aroots ℂ = {focusRoot β M, conj (focusRoot β M)} := by
  rw [aroots_def, focus_charpoly]
  have he : (X^2 - C ((β : ℝ)*M.trace - 2)*X +
      C ((β : ℝ)^2*M.det - (β : ℝ)*M.trace + 1)).map (algebraMap ℝ ℂ) =
      (X - C (focusRoot β M)) * (X - C (conj (focusRoot β M))) := by
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
      map_X, map_C, map_C]
    change X^2 - C (((β : ℝ)*M.trace - 2 : ℝ) : ℂ)*X +
      C (((β : ℝ)^2*M.det - (β : ℝ)*M.trace + 1 : ℝ) : ℂ) = _
    rw [← focus_sum, ← focus_product β h, map_add, map_mul]
    ring
  rw [he, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

end Algebra

namespace Θ

variable (θ : Θ) {β : Sensitivity} {p : ℝ × ℝ} {V : Valuation Classes}

theorem field_roots (hp : θ.field β p = 0) (h : FocusBounds (θ.focusMatrix p)) :
    complexCharacteristicRoots (fderiv ℝ (θ.field β) p).toLinearMap =
      {focusRoot β (θ.focusMatrix p), conj (focusRoot β (θ.focusMatrix p))} := by
  rw [complexCharacteristicRoots, ← LinearMap.charpoly_toMatrix _ (Basis.finTwoProd ℝ),
    θ.field_derivative_matrix hp, h.roots]

end Θ

end CQL.Cycling.Robust
