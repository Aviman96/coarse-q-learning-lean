module

public import CQL.Folds.Scaling
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The separately affine state determinant

Each row is the corresponding row of the identity less the row of
the assessment derivative multiplied by the row scale. The rows need
not be independent, nor the scaled row nonconstant.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Function Matrix
variable {W ι : Type*} [DecidableEq ι] [Fintype ι]

def matrixRows (A : W → Matrix ι ι ℝ) (x : Rows W ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (1 : Matrix ι ι ℝ) i j - x.2 i * A x.1 i j

def rowsDet (A : W → Matrix ι ι ℝ) (x : Rows W ι) := (matrixRows A x).det

theorem rowsDet_zero (A : W → Matrix ι ι ℝ) (w : W) : rowsDet A (w,0) ≠ 0 := by
  have he : matrixRows A (w,0) = 1 := by
    ext i j
    simp [matrixRows]
  rw [rowsDet,he,det_one]
  exact one_ne_zero

omit [Fintype ι] in
theorem row_update (A : W → Matrix ι ι ℝ) (x : Rows W ι) (i : ι) (t : ℝ) :
    matrixRows A (write x i t) =
      (matrixRows A x).updateRow i ((1 : Matrix ι ι ℝ) i + t • (- A x.1 i)) := by
  ext j k
  by_cases h : j = i
  · subst j
    simp [matrixRows,write,sub_eq_add_neg]
  simp only [Matrix.updateRow_apply, ite_eq_right h]
  simp [matrixRows,write,h]

theorem rowsDet_separate (A : W → Matrix ι ι ℝ) : Separate (rowsDet A) := by
  intro x i t
  simp only [rowsDet,row_update,det_updateRow_add,det_updateRow_smul]
  ring

end CQL.Folds
