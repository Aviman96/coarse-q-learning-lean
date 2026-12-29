module

public import CQL.Equilibrium.ScaledNonsingular
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Relative scores at unit sensitivity

Use the last coordinate as anchor. Projecting after applying the
derivative to a zero-anchored vector gives the two-dimensional block.
-/

@[expose] public section
noncomputable section
namespace CQL.Scaled

abbrev Three := Valuation (Fin 3)
abbrev Two := Valuation (Fin 2)
abbrev Block := Matrix (Fin 2) (Fin 2) ℝ

def quot : Three →ₗ[ℝ] Two where
  toFun v i := v i.castSucc - v 2
  map_add' v w := by ext i; simp; ring
  map_smul' c v := by ext i; simp [mul_sub]

def incl : Two →ₗ[ℝ] Three where
  toFun v := ![v 0,v 1,0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

theorem incl_quot (v : Three) : incl (quot v) = v - v 2 • (1 : Three) := by
  ext i
  fin_cases i <;> norm_num [incl,quot,Fin.castSucc]

theorem reduce (A : Module.End ℝ Three) (h : A 1 = 0) (v : Three) :
    A (incl (quot v)) = A v := by rw [incl_quot,map_sub,map_smul,h,smul_zero,sub_zero]

def relative (A : Module.End ℝ Three) : Block :=
  LinearMap.toMatrix' (quot.comp (A.comp incl))

theorem relative_entries (A : Module.End ℝ Three) (i j : Fin 2) :
    relative A i j = LinearMap.toMatrix' A i.castSucc j.castSucc -
      LinearMap.toMatrix' A 2 j.castSucc := by
  have he : incl (Pi.single j (1:ℝ)) = Pi.single j.castSucc (1:ℝ) := by
    ext k
    fin_cases j <;> fin_cases k <;> norm_num [incl,Pi.single_apply,Fin.castSucc]
  simp only [relative,LinearMap.toMatrix'_apply,LinearMap.comp_apply,he]
  rfl

variable {H : MenuSupport (Fin 3)}

def plane (p : Parameters H) (y : Three) : Block :=
  relative (fderiv ℝ (assessment (plant p) 1) y).toLinearMap

theorem regular_of_plane (p : Parameters H) (y : Three) (h : (plane p y).det ≠ 0) :
    Regular p 2 y := by
  apply regular_of_kernel
  intro v hv
  let A := (fderiv ℝ (assessment (plant p) 1) y).toLinearMap
  have hA : A 1 = 0 := fderiv_assessment_one _ _ _
  have hx : A v = intercept 2 v := hv
  have he : quot v = 0 := by
    have hu : IsUnit (plane p y) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    rw [Matrix.mulVec_zero]
    change (relative A).mulVec (quot v) = 0
    rw [relative,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,LinearMap.comp_apply,
      reduce A hA,hx]
    ext i
    exact sub_self _
  have hz : A v = 0 := by rw [← reduce A hA v,he,map_zero,map_zero]
  have hi : v 2 = 0 := congrFun (hx.symm.trans hz) 2
  have hr := incl_quot v
  rw [he,map_zero,hi,zero_smul,sub_zero] at hr
  exact hr.symm

end CQL.Scaled
