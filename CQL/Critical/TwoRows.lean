module

public import CQL.Critical.Discriminant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Detecting an adjacent pair from a two-row specialization

The rectangular determinant identity reduces the witness to an
ordinary two-by-two determinant. All scales other than the two
selected ones are set to zero.
-/

@[expose] public section
noncomputable section
namespace CQL.Critical
open CQL.Folds Function Matrix
variable {W ι : Type*} [DecidableEq ι] [Fintype ι]
    {i j : ι} (A : W → Matrix ι ι ℝ)

theorem sample_two (h : i ≠ j) (w : W) (s t : ℝ) :
    sample (rowsDet A) i j s t (w,0) =
      (1 - A w i i * s) * (1 - A w j j * t) - A w i j * t * (A w j i * s) := by
  let U : Matrix ι (Fin 2) ℝ := Matrix.of fun k r =>
    if r = 0 then if k = i then s else 0 else if k = j then t else 0
  let V : Matrix (Fin 2) ι ℝ := Matrix.of fun r k =>
    if r = 0 then A w i k else A w j k
  have he : matrixRows A (write (write (w,0) j t) i s) = 1 - U * V := by
    ext k l
    by_cases h₁ : k = i
    · subst k
      simp [matrixRows,write,U,V,Matrix.mul_apply,Fin.sum_univ_two,h]
    by_cases h₂ : k = j
    · subst k
      simp [matrixRows,write,U,V,Matrix.mul_apply,Fin.sum_univ_two,h₁]
    simp [matrixRows,write,U,V,Matrix.mul_apply,h₁,h₂]
  rw [sample,rowsDet,he,det_one_sub_mul_comm,det_fin_two]
  simp [U,V,Matrix.mul_apply,mul_ite]

theorem minor_two (h : i ≠ j) (w : W) :
    minor (rowsDet A) i j (w,0) = -(A w i j * A w j i) := by
  simp only [minor,sample_two A h]
  ring

theorem minor_exists (h : i ≠ j) (w : W) (hi : A w i j ≠ 0) (hj : A w j i ≠ 0) :
    ∃ a, minor (rowsDet A) i j a ≠ 0 :=
  ⟨(w,0),by rw [minor_two A h]; exact neg_ne_zero.mpr (mul_ne_zero hi hj)⟩

end CQL.Critical
