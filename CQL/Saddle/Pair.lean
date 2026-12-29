module

public import CQL.Saddle.Wedge
public import CQL.Dynamics.LocalSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The real and imaginary parts of a complex eigenvector
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Blocks ι}
open Polynomial

theorem eigen_column {z : ℂ} (hz : z ∈ complexCharacteristicRoots A.toLin') :
    ∃ x : ι → ℂ, x ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ x = z • x := by
  rw [complexCharacteristicRoots,charpoly_toLin',aroots_def,← charpoly_map] at hz
  let B := A.map (algebraMap ℝ ℂ)
  have he := (mem_roots B.charpoly_monic.ne_zero).mp hz
  rw [IsRoot.def,eval_charpoly] at he
  have hn : ¬ Function.Injective (scalar ι z - B).mulVec := by
    rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,he]
    exact not_isUnit_zero
  obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hn
  have h : (scalar ι z - B) *ᵥ (x-y) = 0 := by
    rw [mulVec_sub,hxy,sub_self]
  have hs : scalar ι z = z • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [scalar_apply,h]
  rw [sub_mulVec,hs,smul_mulVec,one_mulVec] at h
  exact ⟨x-y,sub_ne_zero.mpr hne,(sub_eq_zero.mp h).symm⟩

theorem Nonresonant.axis (h : Nonresonant A)
    {z : ℂ} (hz : z ∈ complexCharacteristicRoots A.toLin') (hr : z.re = 0) : z = 0 := by
  obtain ⟨x,hx,he⟩ := eigen_column hz
  let u := fun i => (x i).re
  let v := fun i => (x i).im
  have hu : A *ᵥ u = (-z.im) • v := by
    ext i
    have hi := congrArg Complex.re (congrFun he i)
    simpa [mulVec,dotProduct,Complex.re_sum,Complex.mul_re,hr,u,v] using hi
  have hv : A *ᵥ v = z.im • u := by
    ext i
    have hi := congrArg Complex.im (congrFun he i)
    simpa [mulVec,dotProduct,Complex.im_sum,Complex.mul_im,hr,u,v] using hi
  by_cases ha : z.im = 0
  · exact Complex.ext hr ha
  obtain ⟨hu0,hv0⟩ := h.no_rotation hu hv ha
  exact (hx (funext fun i => Complex.ext (congrFun hu0 i) (congrFun hv0 i))).elim

end CQL.Saddle
