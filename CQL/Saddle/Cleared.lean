module

public import CQL.Saddle.Polynomial
public import CQL.Critical.Discriminant
public import CQL.Critical.AnalyticZeros
public import CQL.Folds.MatrixRows
import Mathlib.Tactic.Ring

/-!
# Clearing the pivot scale

Solving an affine determinant equation in a pivot row leaves an
expression with a denominator. The test only needs the numerator
matrix, which is analytic everywhere and ignores the pivot coordinate.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Matrix
open scoped Matrix
variable {ι W : Type*} [Fintype ι] [DecidableEq ι] {A : W → Blocks ι}
    {x : Rows W ι} {i : ι}

def reset (A : W → Blocks ι) (i : ι) (t : ℝ) (x : Rows W ι) :=
  rowsDet A (write x i t)

def slope (A : W → Blocks ι) (i : ι) (x : Rows W ι) := reset A i 1 x - reset A i 0 x

def cleared (A : W → Blocks ι) (i : ι) (x : Rows W ι) : Blocks ι :=
  Matrix.of fun k l =>
    slope A i x * (1 : Blocks ι) k l -
      (if k = i then - reset A i 0 x else slope A i x * x.2 k) * A x.1 k l

theorem reset_equation (h : rowsDet A x = 0) (i : ι) :
    slope A i x * x.2 i = - reset A i 0 x := by
  have he := (rowsDet_separate A).expand x i
  rw [h] at he
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he.symm)

theorem slope_ne (h : rowsDet A x = 0) (hp : rowsDet A (write x i 0) ≠ 0) :
    slope A i x ≠ 0 := by
  intro hn
  have he := reset_equation h i
  rw [hn,zero_mul,eq_comm,neg_eq_zero] at he
  exact hp he

theorem cleared_eq (h : rowsDet A x = 0) (i : ι) :
    cleared A i x = slope A i x • matrixRows A x := by
  ext k l
  simp only [cleared,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,matrixRows]
  rw [← reset_equation h i]
  by_cases hk : k = i
  · rw [hk,ite_eq_left rfl]
    ring
  rw [ite_eq_right hk]
  ring

theorem cleared_write (A : W → Blocks ι) (x : Rows W ι) (i : ι) (t : ℝ) :
    cleared A i (write x i t) = cleared A i x := by
  have he (r : ℝ) : reset A i r (write x i t) = reset A i r x := by
    simp [reset,write]
  ext k l
  by_cases hk : k = i
  · simp only [cleared,Matrix.of_apply,hk,slope,he]
    rfl
  simp only [cleared,Matrix.of_apply,ite_eq_right hk,slope,he]
  simp [write,hk]

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem test_ignores (A : W → Blocks ι) (i : ι) :
    Ignores (fun y => test (cleared A i y)) (axis W i) := by
  intro y t
  simp only [slide,cleared_write]

theorem cleared_analytic (hd : ∀ y, AnalyticAt ℝ (rowsDet A) y)
    (ha : ∀ k l w, AnalyticAt ℝ (fun y => A y k l) w) (i : ι) (x : Rows W ι) :
    AnalyticAt ℝ (fun y => test (cleared A i y)) x := by
  have hr (t : ℝ) : AnalyticAt ℝ (reset A i t) x :=
    (hd _).comp (f := fun y => write y i t) (analytic_write i t x)
  have hs : AnalyticAt ℝ (slope A i) x := (hr 1).sub (hr 0)
  apply test_analytic
  intro k l
  simp only [cleared,Matrix.of_apply]
  refine (hs.fun_mul analyticAt_const).fun_sub (AnalyticAt.fun_mul ?_
    ((ha k l x.1).comp analyticAt_fst))
  by_cases hk : k = i
  · simp only [ite_eq_left hk]
    exact (hr 0).neg
  simp only [ite_eq_right hk]
  exact hs.fun_mul (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).analyticAt _).comp
    analyticAt_snd)

end CQL.Saddle
