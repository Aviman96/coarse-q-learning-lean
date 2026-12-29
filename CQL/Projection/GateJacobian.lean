module

public import CQL.Projection.GraphJacobian
public import CQL.Projection.Gates
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Jacobians on the two open faces of the gate

Changing the first row of a derivative by a positive factor preserves
its orientation. A constant translation of the remaining components
does not affect the determinant.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {L K : Up ι → ℝ} {F : Up ι → Space ι} {z : Up ι}

theorem scale_section (hL : ContDiff ℝ ∞ L) (hK : ContDiff ℝ ∞ K) (hF : ContDiff ℝ ∞ F)
    {a : ℝ} (h : fderiv ℝ K z = a • fderiv ℝ L z) :
    jac (sectionMap K F) z = a * jac (sectionMap L F) z := by
  classical
  have hl : ContDiff ℝ ∞ (sectionMap L F) := stack_smooth hL hF
  have hk : ContDiff ℝ ∞ (sectionMap K F) := stack_smooth hK hF
  rw [← density_rows hk, ← density_rows hl]
  let M := matrix (rows (sectionMap L F)) z
  have hm : matrix (rows (sectionMap K F)) z = M.updateRow none (a • M none) := by
    ext r j
    cases r with
    | none =>
      rw [Matrix.updateRow_self, Pi.smul_apply]
      change fderiv ℝ K z (axis j) = a • fderiv ℝ L z (axis j)
      rw [h]
      rfl
    | some i =>
      rw [Matrix.updateRow_ne (by simp)]
      rfl
  unfold density
  rw [hm,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self]

theorem translate_section (hL : ContDiff ℝ ∞ L) (hF : ContDiff ℝ ∞ F) (z : Up ι) (b : Space ι) :
    jac (sectionMap L (fun x => F x - b)) z = jac (sectionMap L F) z := by
  have hs : ContDiff ℝ ∞ (sectionMap L F) := stack_smooth hL hF
  have he : sectionMap L (fun x => F x - b) = fun x => sectionMap L F x - stack 0 b := by
    funext x j
    cases j with
    | none => exact (sub_zero _).symm
    | some i => rfl
  have hh := ((hs.differentiable (by simp) z).hasFDerivAt.sub_const (stack 0 b)).fderiv
  unfold jac
  rw [he,hh]

theorem gate_jac (hL : ContDiff ℝ ∞ L) (hK : ContDiff ℝ ∞ K) (hF : ContDiff ℝ ∞ F)
    (hz : L z = 0) (hp : 0 < K z) :
    jac (sectionMap (fun x => gate (L x) (K x)) F) z =
      Real.smoothTransition (K z) * jac (sectionMap L F) z :=
  scale_section hL (gate_smooth hL hK) hF (gate_deriv hL hK hz hp)

theorem gate_second (hL : ContDiff ℝ ∞ L) (hK : ContDiff ℝ ∞ K) (hF : ContDiff ℝ ∞ F)
    (hz : K z = 0) (hp : 0 < L z) :
    jac (sectionMap (fun x => gate (L x) (K x)) F) z =
      Real.smoothTransition (L z) * jac (sectionMap K F) z := by
  rw [show (fun x => gate (L x) (K x)) = (fun x => gate (K x) (L x)) from
    funext fun x => gate_swap (L x) (K x)]
  exact gate_jac hK hL hF hz hp

end CQL.Projection
