module

public import CQL.Saddle.Alternating
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Analyticity of the alternating determinant

All maps of matrices are treated entry by entry. In particular no
choice of norm on the matrix space enters the argument.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Blocks ι} {p : E}

theorem operator_analytic (ha : ∀ i j, AnalyticAt ℝ (fun x => A x i j) p)
    (X : Blocks ι) (i j : ι) :
    AnalyticAt ℝ (fun x => operator (A x) X i j) p := by
  let Y := X - Xᵀ
  change AnalyticAt ℝ (fun x => ((A x * Y) i j + (Y * (A x)ᵀ) i j) +
    (X + Xᵀ) i j) p
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  refine AnalyticAt.fun_add (AnalyticAt.fun_add ?_ ?_) analyticAt_const
  · exact Finset.analyticAt_fun_sum _ fun k _ => (ha i k).fun_mul analyticAt_const
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.fun_mul (ha j k)

variable [DecidableEq ι]

theorem expand (L : Blocks ι →ₗ[ℝ] ℝ) (X : Blocks ι) :
    L X = ∑ i, ∑ j, X i j * L (Matrix.single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

theorem test_analytic (ha : ∀ i j, AnalyticAt ℝ (fun x => A x i j) p) :
    AnalyticAt ℝ (fun x => test (A x)) p := by
  let b := Matrix.stdBasis ℝ ι ι
  simp_rw [test,← LinearMap.det_toMatrix b,Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  simp_rw [LinearMap.toMatrix_apply]
  change AnalyticAt ℝ (fun x => (b.coord (σ i)) (operator (A x) (b i))) p
  have he (x : E) := expand (b.coord (σ i)) (operator (A x) (b i))
  simp_rw [he]
  refine Finset.analyticAt_fun_sum _ fun j _ => Finset.analyticAt_fun_sum _ fun k _ => ?_
  exact (operator_analytic ha (b i) j k).fun_mul analyticAt_const

end CQL.Saddle
