module

public import CQL.Examples.CyclingJointLinearization
public import CQL.Dynamics.LocalSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! E.1(ii) in Appendix E, lines 2794–2800 and 2894–2902, PDF pp. 82, 84.
Characteristic roots are counted with algebraic multiplicity, at every finite
sensitivity including zero and the nonhyperbolic critical value eight. -/

@[expose] public section
noncomputable section
open Matrix Polynomial Module
namespace CQL.Cycling

def planarMatrix (β : Sensitivity) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(β:ℝ)/4-1, -(β:ℝ)/4; (β:ℝ)/4, -1]

theorem toMatrix_planarJacobian (β : Sensitivity) :
    LinearMap.toMatrix (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ) (planarJacobian β).toLinearMap = planarMatrix β := by
  apply (Matrix.toLin (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)).injective
  rw [Matrix.toLin_toMatrix]
  apply LinearMap.ext
  intro u
  rw [planarMatrix,Matrix.toLin_finTwoProd_apply]
  change planarJacobian β u = _
  rw [planarJacobian_apply]
  apply Prod.ext <;> dsimp <;> ring

def positiveRoot (β : Sensitivity) : ℂ := ⟨(β:ℝ)/8-1, Real.sqrt 3*(β:ℝ)/8⟩
def negativeRoot (β : Sensitivity) : ℂ := ⟨(β:ℝ)/8-1, -(Real.sqrt 3*(β:ℝ)/8)⟩

theorem planar_charpoly (β : Sensitivity) : (planarJacobian β).toLinearMap.charpoly =
    X^2 - C ((β:ℝ)/4-2) * X + C (1-(β:ℝ)/4+((β:ℝ)/4)^2) := by
  have ht : (planarMatrix β).trace = (β:ℝ)/4-2 := by
    simp [planarMatrix,Matrix.trace,Fin.sum_univ_two]
    ring
  have hd : (planarMatrix β).det = 1-(β:ℝ)/4+((β:ℝ)/4)^2 := by
    simp [planarMatrix,Matrix.det_fin_two]
    ring
  rw [← LinearMap.charpoly_toMatrix _ (Basis.finTwoProd ℝ),toMatrix_planarJacobian,Matrix.charpoly_fin_two,ht,hd]

private theorem root_sum (β : Sensitivity) : positiveRoot β + negativeRoot β = (((β:ℝ)/4-2:ℝ):ℂ) := by
  apply Complex.ext <;> simp [positiveRoot,negativeRoot]
  ring

private theorem root_product (β : Sensitivity) : positiveRoot β * negativeRoot β = ((1-(β:ℝ)/4+((β:ℝ)/4)^2:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.ofReal_re,positiveRoot,negativeRoot]
    linear_combination ((β:ℝ)^2/64) * (Real.sq_sqrt (by norm_num : (0:ℝ)≤3))
  · simp only [Complex.mul_im,Complex.ofReal_im,positiveRoot,negativeRoot]
    ring

theorem planar_roots (β : Sensitivity) :
    complexCharacteristicRoots (planarJacobian β).toLinearMap = {positiveRoot β,negativeRoot β} := by
  rw [complexCharacteristicRoots,aroots_def,planar_charpoly]
  have he : (X^2-C ((β:ℝ)/4-2)*X+C (1-(β:ℝ)/4+((β:ℝ)/4)^2)).map (algebraMap ℝ ℂ) =
      (X-C (positiveRoot β))*(X-C (negativeRoot β)) := by
    rw [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,map_X,map_C,map_C]
    change X^2 - C (((β:ℝ)/4-2:ℝ):ℂ)*X + C ((1-(β:ℝ)/4+((β:ℝ)/4)^2:ℝ):ℂ) = _
    rw [← root_sum,← root_product,map_add,map_mul]
    ring
  rw [he,roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),roots_X_sub_C,roots_X_sub_C]
  rfl

theorem jointChart_dimension : Module.finrank ℝ JointChart = 5 := by
  simp [JointChart,Valuation,Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Classes]

theorem chart_charpoly (β : Sensitivity) : (chartJacobian β).toLinearMap.charpoly =
    (planarJacobian β).toLinearMap.charpoly * (X+1)^3 := by
  let b := Basis.finTwoProd ℝ
  let e := Pi.basisFun ℝ Classes
  let N : Module.End ℝ (Valuation Classes) := -LinearMap.id
  have hb : LinearMap.toMatrix (b.prod e) (b.prod e) (chartJacobian β).toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b b (planarJacobian β).toLinearMap)
        (LinearMap.toMatrix e b (transverseCoupling β).toLinearMap) 0 (LinearMap.toMatrix e e N) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply,chartJacobian_apply,N]
    by_cases h : i = j <;> simp [h,Matrix.one_apply]
  have hn : LinearMap.toMatrix e e N = Matrix.diagonal (fun _ => (-1:ℝ)) := by
    ext i j
    by_cases h : i = j <;> simp [N,LinearMap.toMatrix_apply,h]
  rw [← LinearMap.charpoly_toMatrix _ (b.prod e),hb,Matrix.charpoly_fromBlocks_zero₂₁,LinearMap.charpoly_toMatrix,
    hn,Matrix.charpoly_diagonal]
  simp [Classes]

theorem chart_roots (β : Sensitivity) :
    complexCharacteristicRoots (chartJacobian β).toLinearMap =
      {positiveRoot β,negativeRoot β} + Multiset.replicate 3 (-1) := by
  have hx : (X+1 : Polynomial ℝ) ≠ 0 := by simpa using X_add_C_ne_zero (1:ℝ)
  have hr : (X+1 : Polynomial ℝ).aroots ℂ = {-1} := by
    rw [aroots_def,Polynomial.map_add,map_X,Polynomial.map_one,← C_1,roots_X_add_C]
  rw [complexCharacteristicRoots,chart_charpoly,aroots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (pow_ne_zero _ hx)),
    aroots_pow,hr,Multiset.nsmul_singleton]
  simpa only [complexCharacteristicRoots] using congrArg (· + Multiset.replicate 3 (-1:ℂ)) (planar_roots β)

end CQL.Cycling
