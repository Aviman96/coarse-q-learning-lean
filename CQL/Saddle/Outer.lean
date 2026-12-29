module

public import CQL.Saddle.Alternating
import Mathlib.Tactic.Abel

/-!
# Outer products of two real directions

The alternating test detects a pair of linearly independent
vectors each of which is sent to a multiple of the other.
The two multipliers are allowed to vanish.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]
variable {A : Blocks ι} {x y : ι → ℝ} {a b : ℝ}

theorem Nonresonant.outer (h : Nonresonant A)
    (hx : A *ᵥ x = a • y) (hy : A *ᵥ y = b • x) :
    vecMulVec x y = vecMulVec y x := by
  apply sub_eq_zero.mp
  apply h
  · rw [transpose_sub,transpose_vecMulVec,transpose_vecMulVec,neg_sub]
  rw [action,mul_sub,sub_mul,mul_vecMulVec,mul_vecMulVec,vecMulVec_mul,
    vecMulVec_mul,vecMul_transpose,vecMul_transpose,hx,hy,smul_vecMulVec,
    smul_vecMulVec,vecMulVec_smul,vecMulVec_smul]
  abel

theorem Nonresonant.line (h : Nonresonant A)
    (hx : A *ᵥ x = a • y) (hy : A *ᵥ y = b • x) (hne : x ≠ 0) :
    ∃ c : ℝ, y = c • x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hne
  refine ⟨y i / x i, ?_⟩
  ext j
  have he := congrArg (fun M => M i j) (h.outer hx hy)
  simp only [vecMulVec_apply] at he
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm]
  exact he

theorem Nonresonant.kernel_line (h : Nonresonant A)
    (hx : A *ᵥ x = 0) (hy : A *ᵥ y = 0) (hne : x ≠ 0) :
    ∃ c : ℝ, y = c • x :=
  h.line (a := 0) (b := 0) (by rw [hx,zero_smul]) (by rw [hy,zero_smul]) hne

theorem Nonresonant.trivial_chain (h : Nonresonant A)
    (hx : A *ᵥ x = 0) (hy : A *ᵥ y = x) : x = 0 := by
  by_contra hn
  obtain ⟨c,rfl⟩ := h.line (x := x) (y := y) (a := 0) (b := 1)
    (by rw [hx,zero_smul]) (by rw [hy,one_smul]) hn
  rw [mulVec_smul,hx,smul_zero] at hy
  exact hn hy.symm

end CQL.Saddle
