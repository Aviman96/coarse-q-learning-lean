module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# An alternating-matrix test

On skew matrices the map is twice the derivation induced by A.
On symmetric matrices it is twice the identity. Its determinant
therefore tests the skew part without choosing an order on the
index set.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]

abbrev Blocks (ι : Type*) := Matrix ι ι ℝ

def action (A X : Blocks ι) := A * X + X * Aᵀ

def operator (A : Blocks ι) : Module.End ℝ (Blocks ι) where
  toFun Y := action A (Y - Yᵀ) + (Y + Yᵀ)
  map_add' X Y := by
    simp only [action,transpose_add,add_sub_add_comm,mul_add,add_mul]
    abel
  map_smul' c X := by
    simp only [action,transpose_smul,RingHom.id_apply,← smul_sub,smul_mul_assoc,
      mul_smul_comm,smul_add]

def test (A : Blocks ι) := LinearMap.det (operator A)

def Nonresonant (A : Blocks ι) : Prop :=
  ∀ X : Blocks ι, Xᵀ = -X → action A X = 0 → X = 0

variable {A X : Blocks ι}

theorem action_skew (h : Xᵀ = -X) : (action A X)ᵀ = - action A X := by
  simp only [action,transpose_add,transpose_mul,transpose_transpose,h,neg_mul,mul_neg]
  abel

theorem action_zero (h : operator A X = 0) : action A (X - Xᵀ) = 0 := by
  have hs : (X - Xᵀ)ᵀ = -(X - Xᵀ) := by rw [transpose_sub,transpose_transpose,neg_sub]
  change action A (X - Xᵀ) + (X + Xᵀ) = 0 at h
  have ht := congrArg Matrix.transpose h
  rw [transpose_add,action_skew hs,transpose_add,transpose_transpose,add_comm Xᵀ X,
    transpose_zero] at ht
  ext i j
  have h₁ := congrArg (fun M : Blocks ι => M i j) h
  have h₂ := congrArg (fun M : Blocks ι => M i j) ht
  simp only [Matrix.add_apply,Matrix.zero_apply,Matrix.neg_apply] at h₁ h₂ ⊢
  linarith

theorem test_ne (h : Nonresonant A) : test A ≠ 0 := by
  rw [test,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff]
  apply LinearMap.ker_eq_bot'.mpr
  intro X hx
  have hz := action_zero hx
  have he := h _ (show (X - Xᵀ)ᵀ = -(X - Xᵀ) by
    rw [transpose_sub,transpose_transpose,neg_sub]) hz
  change action A (X - Xᵀ) + (X + Xᵀ) = 0 at hx
  rw [hz,zero_add,← sub_eq_zero.mp he] at hx
  ext i j
  have h₁ := congrArg (fun M : Blocks ι => M i j) hx
  simp only [Matrix.add_apply,Matrix.zero_apply] at h₁ ⊢
  linarith

theorem nonresonant (h : test A ≠ 0) : Nonresonant A := by
  rw [test,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff] at h
  intro X hx ha
  apply LinearMap.ker_eq_bot'.mp h
  change action A (X - Xᵀ) + (X + Xᵀ) = 0
  rw [hx,sub_neg_eq_add,add_neg_cancel,add_zero]
  unfold action at ha ⊢
  rw [mul_add,add_mul,add_add_add_comm,ha,add_zero]

end CQL.Saddle
