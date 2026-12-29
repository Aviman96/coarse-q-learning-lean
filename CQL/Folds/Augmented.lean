module

public import CQL.Folds.MatrixRows
public import CQL.Folds.CramerAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Analytic.Constructions

/-!
# Projection in valuation, sensitivity and row scales

At fixed scale and shift, the augmented map is the residual together
with its state determinant. On the full parameterization its last
coordinate is the determinant of the separately scaled rows.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Function
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

abbrev Plane (ι : Type*) := (ι → ℝ) × ℝ
abbrev Assessment (ι : Type*) := Plane ι → (ι → ℝ)

def residual (g : Assessment ι) (c l : ι → ℝ) (x : Plane ι) := x.1 - (l * g x + c)

def scaleMap (g : Assessment ι) (x : Rows (Plane ι) ι) :=
  (x.1.1 - x.2 * g x.1, x.2)

def stateMatrix (g : Assessment ι) (x : Plane ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ g x (Pi.single j 1,0) i

variable {g : Assessment ι}

theorem residual_det (x : Plane ι) (hg : DifferentiableAt ℝ g x) (c l : ι → ℝ) :
    stateDet (residual g c l) x = rowsDet (stateMatrix g) (x,l) := by
  have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub
    ((hg.hasFDerivAt.const_mul l).add_const c)
  change HasFDerivAt (residual g c l) _ x at hh
  unfold stateDet
  rw [hh.fderiv,← LinearMap.det_toMatrix',rowsDet]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change (Pi.single j 1 : ι → ℝ) i - l i * fderiv ℝ g x (Pi.single j 1,0) i = _
  simp [matrixRows,stateMatrix,Matrix.one_apply,Pi.single_apply]

omit [DecidableEq ι] in
theorem analytic_scale (hg : ∀ x, AnalyticAt ℝ g x) (x : Rows (Plane ι) ι) :
    AnalyticAt ℝ (scaleMap g) x := by
  have hu : AnalyticAt ℝ Prod.fst x := analyticAt_fst
  have hv : AnalyticAt ℝ Prod.snd x := analyticAt_snd
  exact ((analyticAt_fst.comp hu).sub (hv.mul ((hg x.1).comp hu))).prod hv

theorem analytic_rows (hg : ∀ x, AnalyticAt ℝ g x) (x : Rows (Plane ι) ι) :
    AnalyticAt ℝ (rowsDet (stateMatrix g)) x := by
  unfold rowsDet
  simp_rw [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  simp only [matrixRows,Matrix.of_apply,stateMatrix]
  have hu : AnalyticAt ℝ Prod.fst x := analyticAt_fst
  have hv : AnalyticAt ℝ Prod.snd x := analyticAt_snd
  have he (j : ι) : AnalyticAt ℝ (fun y : Rows (Plane ι) ι =>
      fderiv ℝ g y.1 (Pi.single j 1,0)) x :=
    ((ContinuousLinearMap.apply ℝ (ι → ℝ) ((Pi.single j 1, 0) : Plane ι)).analyticAt _).comp
      ((hg x.1).fderiv.comp hu)
  let π : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (σ i)
  exact analyticAt_const.sub (((π.analyticAt _).comp hv).mul ((π.analyticAt _).comp (he i)))

end CQL.Folds
