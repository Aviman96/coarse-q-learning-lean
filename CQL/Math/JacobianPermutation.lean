module

public import CQL.Math.JacobianRows

/-!
# Cancellation in the signed sum

For each remaining row, exchange its assigned input with the removed
row's input. This preserves the mixed derivative and every other
factor. The permutation sign changes.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open Equiv

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : Rows ι}

def parity (σ : Perm ι) : ℝ := ((Perm.sign σ : ℤ) : ℝ)

theorem parity_swap (σ : Perm ι) {i j : ι} (h : i ≠ j) :
    parity (σ * swap i j) = -parity σ := by
  simp [parity, Perm.sign_mul, Perm.sign_swap h]

theorem Smooth.mixed_swap (h : Smooth u) (i j : ι) (σ : Perm ι) (x : Space ι) :
    mixed u i j (σ * swap i j) x = mixed u i j σ x := by
  unfold mixed
  congr 1
  · apply Finset.prod_congr rfl
    intro k hk
    have hj := (Finset.mem_erase.mp hk).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hi hj]
  · simp only [Perm.mul_apply, swap_apply_left, swap_apply_right]
    exact partial_commute (h j) _ _ _

theorem Smooth.cancel_mixed (h : Smooth u) {i j : ι} (hij : i ≠ j) (x : Space ι) :
    ∑ σ : Perm ι, parity σ * mixed u i j σ x = 0 := by
  let f := fun σ : Perm ι => parity σ * mixed u i j σ x
  have he (σ : Perm ι) : f (σ * swap i j) = -f σ := by
    unfold f
    rw [parity_swap σ hij, h.mixed_swap, neg_mul]
  have hs : (∑ σ : Perm ι, f (σ * swap i j)) = ∑ σ, f σ :=
    Equiv.sum_comp (Equiv.mulRight (swap i j)) f
  simp only [he, Finset.sum_neg_distrib] at hs
  exact neg_eq_self.mp hs

theorem Smooth.cancel_flux (h : Smooth u) (i : ι) (x : Space ι) :
    ∑ σ : Perm ι, parity σ * ((∑ j ∈ Finset.univ.erase i, mixed u i j σ x) * u i x) = 0 := by
  simp only [← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hz (j : ι) (hj : j ∈ Finset.univ.erase i) :=
    h.cancel_mixed (Finset.mem_erase.mp hj).1.symm x
  rw [Finset.sum_eq_zero hz, zero_mul]

end CQL.Orientation
