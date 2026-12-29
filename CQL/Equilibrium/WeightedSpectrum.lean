module

public import CQL.Dynamics.LocalSpectrum
public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-!
# Real spectrum of a diagonally weighted positive semidefinite matrix

The diagonal may have either sign, and the second factor need not
be invertible. The characteristic polynomial of the product minus
the identity is the characteristic polynomial of a symmetric matrix.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open Polynomial Matrix
open scoped MatrixOrder
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem symmetric_replacement (d : S → ℝ) (H : Matrix S S ℝ) (h : H.PosSemidef) :
    ∃ B : Matrix S S ℝ, B.IsHermitian ∧
      (diagonal d * H - 1).charpoly = B.charpoly := by
  let R := CFC.sqrt H
  have hr : R * R = H := CFC.sqrt_mul_sqrt_self H (nonneg_iff_posSemidef.mpr h)
  have herm : R.IsHermitian :=
    isHermitian_iff_isSelfAdjoint.mpr (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg H))
  refine ⟨R * (diagonal d * R) - 1,?_,?_⟩
  · change (R * (diagonal d * R) - 1)ᴴ = _
    rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_mul,
      herm.eq,(isHermitian_diagonal d).eq,mul_assoc]
  · have eq : (diagonal d * H).charpoly = (R * (diagonal d * R)).charpoly := by
      conv_lhs => rw [← hr,← mul_assoc,charpoly_mul_comm]
    have shift (A : Matrix S S ℝ) : (A - 1).charpoly = A.charpoly.comp (X + C 1) := by
      simpa using charpoly_sub_scalar A 1
    rw [shift,shift,eq]

theorem hermitian_aroot_real {B : Matrix S S ℝ} (h : B.IsHermitian) {z : ℂ}
    (hz : z ∈ B.charpoly.aroots ℂ) : z.im = 0 := by
  have he := (mem_aroots.mp hz).2
  rw [h.charpoly_eq,map_prod,Finset.prod_eq_zero_iff] at he
  obtain ⟨i,_,hi⟩ := he
  rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hi
  rw [hi]
  simp

theorem weighted_aroot_real (d : S → ℝ) {H : Matrix S S ℝ} (h : H.PosSemidef)
    {z : ℂ} (hz : z ∈ (diagonal d * H - 1).charpoly.aroots ℂ) : z.im = 0 := by
  obtain ⟨B,hB,e⟩ := symmetric_replacement d H h
  rw [e] at hz
  exact hermitian_aroot_real hB hz

theorem zero_characteristic_det {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : Module.End ℝ E)
    (hz : 0 ∈ complexCharacteristicRoots L) : LinearMap.det L = 0 := by
  have he : aeval (0 : ℂ) L.charpoly = 0 := (mem_aroots.mp hz).2
  have hc : L.charpoly.coeff 0 = 0 := by
    apply (algebraMap ℝ ℂ).injective
    rw [coeff_zero_eq_aeval_zero',map_zero,he]
  rw [LinearMap.det_eq_sign_charpoly_coeff,hc,mul_zero]

end CQL.Regularity
