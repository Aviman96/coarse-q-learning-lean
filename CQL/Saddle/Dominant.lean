module

public import CQL.Saddle.Cleared
public import CQL.Saddle.Witness
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Nontriviality of the cleared test

A diagonal response at any one base suffices. Set the other row
scales to zero, including any inactive classes. The one-row reset
formula also holds for a singleton index type.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Matrix
open scoped Matrix
variable {ι W : Type*} [Fintype ι] [DecidableEq ι] {A : W → Blocks ι}
    {x : Rows W ι} {i : ι}

theorem reset_zero (A : W → Blocks ι) (i : ι) (w : W) (t : ℝ) :
    reset A i t (w,0) = 1 - A w i i * t := by
  let U : Matrix ι (Fin 1) ℝ := Matrix.of fun k _ => if k = i then t else 0
  let V : Matrix (Fin 1) ι ℝ := Matrix.of fun _ l => A w i l
  have he : matrixRows A (write (w,0) i t) = 1 - U * V := by
    ext k l
    by_cases h : k = i
    · subst k
      simp [matrixRows,write,U,V,Matrix.mul_apply]
    simp [matrixRows,write,U,V,Matrix.mul_apply,h]
  rw [reset,rowsDet,he,det_one_sub_mul_comm,det_fin_one]
  simp [U,V,Matrix.mul_apply,mul_ite]

theorem slope_zero (A : W → Blocks ι) (i : ι) (w : W) :
    slope A i (w,0) = - A w i i := by
  rw [slope,reset_zero,reset_zero]
  ring

theorem distinguished {w : W} (h : A w i i ≠ 0) : test (cleared A i (w,0)) ≠ 0 := by
  refine witness (i := i) (neg_ne_zero.mpr h) ?_ ?_
  · simp [cleared,slope_zero,reset_zero]
  intro k hk r
  by_cases he : k = r
  · subst r
    simp [cleared,hk,slope_zero]
  simp [cleared,hk,he]

theorem nonresonant_of_scale {B : Blocks ι} {d : ℝ}
    (h : test (d • B) ≠ 0) : Nonresonant B := by
  intro X hx ha
  apply nonresonant h X hx
  simpa only [action,transpose_smul,smul_mul_assoc,mul_smul_comm,smul_add,smul_zero]
    using congrArg (fun M => d • M) ha

theorem pass (h : rowsDet A x = 0) (ht : test (cleared A i x) ≠ 0) :
    Nonresonant (matrixRows A x) := by
  rw [cleared_eq h] at ht
  exact nonresonant_of_scale ht

end CQL.Saddle
