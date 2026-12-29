module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# An analytic coordinate given by the state determinant

General support for December B.1, lines 2993–3003. The augmented map keeps
the residual in the first component and uses its state determinant as the
last coordinate.
-/

@[expose] public section
noncomputable section

namespace CQL.Folds

open Filter Function Module
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Determinant of the state derivative of a one-parameter family. -/
def stateDet (H : E × ℝ → E) (x : E × ℝ) : ℝ :=
  LinearMap.det ((fderiv ℝ H x).toLinearMap.comp (LinearMap.inl ℝ E ℝ))

/-- The state determinant adjoined to the residual. -/
def foldMap (H : E × ℝ → E) (x : E × ℝ) : E × ℝ := (H x, stateDet H x)

/-- Full Jacobian determinant in the order (state, parameter). -/
def foldJacobian (H : E × ℝ → E) (x : E × ℝ) : ℝ :=
  LinearMap.det (fderiv ℝ (foldMap H) x).toLinearMap

variable [FiniteDimensional ℝ E]

private theorem analytic_det {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Y} (A : Y → E →ₗ[ℝ] E) (hA : ∀ v, AnalyticAt ℝ (fun x => A x v) p) :
    AnalyticAt ℝ (fun x => LinearMap.det (A x)) p := by
  let b := finBasis ℝ E
  simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  simp_rw [LinearMap.toMatrix_apply]
  exact ((b.coord (σ i)).toContinuousLinearMap.analyticAt _).comp (hA (b i))

variable {H : E × ℝ → E} {p : E × ℝ}

theorem analyticAt_stateDet (hH : AnalyticAt ℝ H p) :
    AnalyticAt ℝ (stateDet H) p := by
  apply analytic_det (fun x => (fderiv ℝ H x).toLinearMap.comp (LinearMap.inl ℝ E ℝ))
  intro v
  exact ((ContinuousLinearMap.apply ℝ E (v, (0 : ℝ))).analyticAt _).comp hH.fderiv

theorem analyticAt_foldMap (hH : AnalyticAt ℝ H p) :
    AnalyticAt ℝ (foldMap H) p :=
  hH.prod (analyticAt_stateDet hH)

theorem analyticAt_foldJacobian (hH : AnalyticAt ℝ H p) :
    AnalyticAt ℝ (foldJacobian H) p := by
  apply analytic_det (fun x => (fderiv ℝ (foldMap H) x).toLinearMap)
  intro v
  exact ((ContinuousLinearMap.apply ℝ (E × ℝ) v).analyticAt _).comp
    (analyticAt_foldMap hH).fderiv

theorem foldJacobian_ne_zero_iff :
    foldJacobian H p ≠ 0 ↔ Injective (fderiv ℝ (foldMap H) p) := by
  unfold foldJacobian
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot]
  rfl

/-- An analytic inverse with both neighborhood identities. -/
theorem exists_analytic_fold_inverse (hH : AnalyticAt ℝ H p) (h0 : H p = 0)
    (hd : stateDet H p = 0) (hi : Injective (fderiv ℝ (foldMap H) p)) :
    ∃ g : E × ℝ → E × ℝ, AnalyticAt ℝ g 0 ∧ g 0 = p ∧
      (∀ᶠ y in 𝓝 p, g (foldMap H y) = y) ∧ (∀ᶠ z in 𝓝 0, foldMap H (g z) = z) := by
  have ha := analyticAt_foldMap hH
  have hc : ContDiffAt ℝ ω (foldMap H) p := ha.contDiffAt
  have hn := foldJacobian_ne_zero_iff.mpr hi
  let L := fderiv ℝ (foldMap H) p
  let e := L.toContinuousLinearEquivOfDetNeZero hn
  have he : HasFDerivAt (foldMap H) e.toContinuousLinearMap p := by
    rw [show e.toContinuousLinearMap = L from L.coe_toContinuousLinearEquivOfDetNeZero hn]
    exact ha.differentiableAt.hasFDerivAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  have hz : foldMap H p = 0 := Prod.ext h0 hd
  refine ⟨hc.localInverse he hω, ?_, ?_, ?_, ?_⟩
  · rw [← hz]
    exact (hc.to_localInverse he hω).analyticAt
  · rw [← hz]
    exact hc.localInverse_apply_image he hω
  · exact (hc.hasStrictFDerivAt he hω).eventually_left_inverse
  · rw [← hz]
    exact (hc.hasStrictFDerivAt he hω).eventually_right_inverse

end CQL.Folds
