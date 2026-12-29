module

public import CQL.Saddle.Alternating
import Mathlib.Tactic.Linarith

/-!
# A nonvanishing test on each row chart

When all other row scales are zero, the cleared matrix is diagonal
off the distinguished row. Its distinguished diagonal entry vanishes.
The skew equation then determines each block without a basis change.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι] {A : Blocks ι} {d : ℝ} {i : ι}

theorem diagonal_row (X : Blocks ι) (k l : ι)
    (h : ∀ r, A k r = if k = r then d else 0) :
    (A * X) k l = d * X k l := by
  simp [Matrix.mul_apply,h]

theorem diagonal_col (X : Blocks ι) (k l : ι)
    (h : ∀ r, A l r = if l = r then d else 0) :
    (X * Aᵀ) k l = X k l * d := by
  simp [Matrix.mul_apply,h]

theorem witness (hd : d ≠ 0) (hi : A i i = 0)
    (h : ∀ k, k ≠ i → ∀ r, A k r = if k = r then d else 0) :
    test A ≠ 0 := by
  apply test_ne
  intro X hx ha
  have he (k l : ι) : (A * X) k l + (X * Aᵀ) k l = 0 :=
    congrArg (fun M : Blocks ι => M k l) ha
  have ho (k l : ι) (hk : k ≠ i) (hl : l ≠ i) : X k l = 0 := by
    have hc := he k l
    rw [diagonal_row X k l (h k hk),diagonal_col X k l (h l hl),mul_comm (X k l)] at hc
    exact (mul_eq_zero.mp (show d * X k l = 0 by linarith)).resolve_left hd
  have hs (l : ι) (hl : l ≠ i) : X i l = 0 := by
    have hu : (A * X) i l = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = i
      · rw [hk,hi,zero_mul]
      rw [ho k l hk hl,mul_zero]
    have hc := he i l
    rw [hu,zero_add,diagonal_col X i l (h l hl)] at hc
    exact (mul_eq_zero.mp hc).resolve_right hd
  have ht (k l : ι) : X l k = -X k l := congrArg (fun M : Blocks ι => M k l) hx
  ext k l
  rw [Matrix.zero_apply]
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      linarith [ht i i]
    exact hs l hl
  by_cases hl : l = i
  · rw [hl,ht i k,hs k hk,neg_zero]
  exact ho k l hk hl

end CQL.Saddle
