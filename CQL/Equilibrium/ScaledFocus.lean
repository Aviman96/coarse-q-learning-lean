module

public import CQL.Equilibrium.ScaledRelative
public import CQL.Dynamics.LocalSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination

/-!
# A scaled real two-dimensional derivative with negative discriminant

This uses the factorization from the E.2 calculation with a variable
trace cutoff, independent of any menu-specific estimates.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled

open Polynomial
open scoped ComplexConjugate

def pairMember (b : ℝ) (M : Block) : ℂ :=
  ⟨b * M.trace / 2 - 1, b * Real.sqrt (4 * M.det - M.trace^2) / 2⟩

theorem pair_parts {b : ℝ} (hb : 0 < b) {M : Block} (ht : 2 * b⁻¹ < M.trace)
    (hd : M.trace ^ 2 < 4 * M.det) :
    0 < (pairMember b M).re ∧ 0 < (pairMember b M).im := by
  constructor
  · have h := mul_lt_mul_of_pos_right ht hb
    rw [mul_assoc,inv_mul_cancel₀ hb.ne',mul_one] at h
    change 0 < b * M.trace / 2 - 1
    linarith
  · exact div_pos (mul_pos hb (Real.sqrt_pos.mpr (sub_pos.mpr hd))) (by norm_num)

private theorem pair_sum (b : ℝ) (M : Block) :
    pairMember b M + conj (pairMember b M) = (((b * M.trace - 2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [pairMember]
  ring

private theorem pair_product (b : ℝ) {M : Block} (hd : M.trace ^ 2 < 4 * M.det) :
    pairMember b M * conj (pairMember b M) =
      (((b ^ 2 * M.det - b * M.trace + 1) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, pairMember]
    linear_combination (b^2 / 4) * Real.sq_sqrt (sub_nonneg.mpr hd.le)
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im, pairMember]
    ring

private theorem block_poly (b : ℝ) (M : Block) :
    (b • M - 1).charpoly = X^2 - C (b*M.trace - 2)*X + C (b^2*M.det - b*M.trace + 1) := by
  have ht : (b • M - 1).trace = b * M.trace - 2 := by
    simp [Matrix.trace, Fin.sum_univ_two]
    ring
  have hd : (b • M - 1).det = b^2 * M.det - b * M.trace + 1 := by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
    ring
  rw [Matrix.charpoly_fin_two, ht, hd]

theorem pair_roots (b : ℝ) {M : Block} (hd : M.trace ^ 2 < 4 * M.det) :
    (b • M - 1).charpoly.aroots ℂ = {pairMember b M, conj (pairMember b M)} := by
  rw [aroots_def, block_poly]
  have he : (X^2 - C (b*M.trace - 2)*X +
      C (b^2*M.det - b*M.trace + 1)).map (algebraMap ℝ ℂ) =
      (X - C (pairMember b M)) * (X - C (conj (pairMember b M))) := by
    rw [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,map_X,map_C,map_C]
    change X^2 - C (((b*M.trace - 2) : ℝ) : ℂ)*X +
      C (((b^2*M.det - b*M.trace + 1) : ℝ) : ℂ) = _
    rw [← pair_sum, ← pair_product b hd, map_add, map_mul]
    ring
  rw [he, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

end CQL.Scaled
