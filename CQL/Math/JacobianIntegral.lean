module

public import CQL.Math.JacobianFlux
public import CQL.Math.JacobianPermutation

/-!
# Integral of the determinant with a compactly supported row

Expand in permutations, move the distinguished row's derivative to the
remaining product, and sum the pairwise cancellations before integrating.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open Equiv MeasureTheory
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {u : Rows ι} {i : ι}

def matrix (u : Rows ι) (x : Space ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => part (u i) j x

def density (u : Rows ι) (x : Space ι) : ℝ := (matrix u x).det

theorem expand (u : Rows ι) (x : Space ι) :
    density u x = ∑ σ : Perm ι, parity σ * term u σ x := by
  unfold density
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem Smooth.integrable_density (h : Smooth u) (hc : HasCompactSupport (u i)) :
    Integrable (density u) := by
  have he : density u = fun x => ∑ σ : Perm ι, parity σ * term u σ x := funext (expand u)
  rw [he]
  exact integrable_finsetSum _ fun σ _ => (h.integrable_term hc σ).const_mul _

theorem Smooth.zero_integral (h : Smooth u) (hc : HasCompactSupport (u i)) :
    ∫ x, density u x = 0 := by
  let g (σ : Perm ι) (x : Space ι) :=
    (∑ j ∈ Finset.univ.erase i, mixed u i j σ x) * u i x
  have hint (σ : Perm ι) : Integrable (fun x => parity σ * g σ x) :=
    (h.integrable_flux hc σ).const_mul _
  calc
    _ = ∑ σ : Perm ι, parity σ * ∫ x, term u σ x := by
      simp only [expand]
      rw [integral_finsetSum _ (fun σ _ => (h.integrable_term hc σ).const_mul (parity σ))]
      simp_rw [integral_const_mul]
    _ = -∑ σ : Perm ι, ∫ x, parity σ * g σ x := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      rw [integral_const_mul, h.flux hc σ, mul_neg]
    _ = -∫ x, ∑ σ : Perm ι, parity σ * g σ x := by
      rw [integral_finsetSum _ (fun σ _ => hint σ)]
    _ = 0 := by
      have hh (x : Space ι) : ∑ σ : Perm ι, parity σ * g σ x = 0 := h.cancel_flux i x
      simp only [hh, integral_zero, neg_zero]

end CQL.Orientation
