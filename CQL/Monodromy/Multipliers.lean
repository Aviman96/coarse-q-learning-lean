module

public import CQL.Monodromy.Derivative
public import CQL.Examples.CyclingSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Characteristic polynomial of the physical time derivative

The full map is block triangular. The two planar roots are left
unrestricted here. The three discrepancy roots are computed with
algebraic multiplicity, even if a planar root happens to coincide.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Monodromy
open Real Set Filter
open scoped Topology ContDiff
variable {β : Sensitivity} {u v : JointChart} {t P : ℝ}

open Matrix Polynomial Module AnalyticFlow

def planeBlock (L : Module.End ℝ JointChart) : Module.End ℝ (ℝ × ℝ) :=
  (LinearMap.fst ℝ _ _).comp (L.comp (LinearMap.inl ℝ _ _))

def coupling (L : Module.End ℝ JointChart) : Normal →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ _ _).comp (L.comp (LinearMap.inr ℝ _ _))

theorem normal_charpoly (t : ℝ) :
    (normal t).charpoly = (X - C (exp (-t)))^3 := by
  let e := Pi.basisFun ℝ Classes
  have hn : LinearMap.toMatrix e e (normal t) = Matrix.diagonal (fun _ => exp (-t)) := by
    ext i j
    by_cases h : i = j <;> simp [normal,LinearMap.toMatrix_apply,h]
  rw [← LinearMap.charpoly_toMatrix _ e,hn,Matrix.charpoly_diagonal]
  simp [Classes]

theorem normal_roots (t : ℝ) : complexCharacteristicRoots (normal t) =
    Multiset.replicate 3 (exp (-t) : ℂ) := by
  have hr : (X - C (exp (-t)) : Polynomial ℝ).aroots ℂ = {((exp (-t) : ℝ) : ℂ)} := by
    rw [aroots_def,Polynomial.map_sub,map_X,map_C,roots_X_sub_C]
    rfl
  rw [complexCharacteristicRoots,normal_charpoly,aroots_pow,hr,Multiset.nsmul_singleton]

theorem full_charpoly (h : Reaches admissible (chartDrift β) u t v) :
    (tangent β t u).charpoly =
      (planeBlock (tangent β t u)).charpoly * (normal t).charpoly := by
  let b := Basis.finTwoProd ℝ
  let e := Pi.basisFun ℝ Classes
  let L := tangent β t u
  have hb : LinearMap.toMatrix (b.prod e) (b.prod e) L =
      Matrix.fromBlocks (LinearMap.toMatrix b b (planeBlock L))
        (LinearMap.toMatrix e b (coupling L)) 0 (LinearMap.toMatrix e e (normal t)) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply,planeBlock,coupling,L,lower_block h]
  rw [← LinearMap.charpoly_toMatrix _ (b.prod e),hb,Matrix.charpoly_fromBlocks_zero₂₁,
    LinearMap.charpoly_toMatrix,LinearMap.charpoly_toMatrix]

theorem full_roots (h : Reaches admissible (chartDrift β) u t v) :
    complexCharacteristicRoots (tangent β t u) =
      complexCharacteristicRoots (planeBlock (tangent β t u)) +
        Multiset.replicate 3 (exp (-t) : ℂ) := by
  rw [← normal_roots]
  unfold complexCharacteristicRoots
  rw [full_charpoly h,aroots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero
    (LinearMap.charpoly_monic _).ne_zero)]

end CQL.Cycling.Monodromy
