module

public import CQL.Math.JacobianComparison
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Jacobian comparison for maps of a real coordinate space

The coordinate determinant agrees with the determinant of the Fréchet
derivative. For smooth maps agreeing off a compact set, integrability
of one Jacobian gives integrability of both and equality of integrals.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open MeasureTheory
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {F G : Space ι → Space ι}

def jac (F : Space ι → Space ι) (x : Space ι) : ℝ := (fderiv ℝ F x).det

def rows (F : Space ι → Space ι) : Rows ι := fun i x => F x i

theorem jac_continuous (h : ContDiff ℝ ∞ F) : Continuous (jac F) :=
  ContinuousLinearMap.continuous_det.comp (h.continuous_fderiv (by simp))

theorem density_rows [DecidableEq ι] (h : ContDiff ℝ ∞ F) (x : Space ι) :
    density (rows F) x = jac F x := by
  change (matrix (rows F) x).det = LinearMap.det (fderiv ℝ F x).toLinearMap
  rw [← LinearMap.det_toMatrix']
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ (fun y => F y i) x (axis j) = _
  rw [fderiv_apply (h.differentiable (by simp) x)]
  rfl

theorem jac_comp (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (x : Space ι) :
    jac (G ∘ F) x = jac G (F x) * jac F x := by
  unfold jac
  rw [fderiv_comp x (hG.differentiable (by simp) _) (hF.differentiable (by simp) _)]
  exact LinearMap.det_comp (fderiv ℝ G (F x)).toLinearMap (fderiv ℝ F x).toLinearMap

theorem integral_jac_eq (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hc : ∀ i, HasCompactSupport (rows F i - rows G i)) (hg : Integrable (jac G)) :
    Integrable (jac F) ∧ (∫ x, jac F x) = ∫ x, jac G x := by
  classical
  have hf : Smooth (rows F) := contDiff_pi.mp hF
  have hg' : Smooth (rows G) := contDiff_pi.mp hG
  obtain ⟨hd, hz⟩ := hf.integral_difference hg' hc
  rw [show density (rows F) = jac F from funext (density_rows hF),
      show density (rows G) = jac G from funext (density_rows hG)] at hd hz
  have hi : Integrable (jac F) := by
    simpa only [sub_add_cancel] using hd.add hg
  rw [integral_sub hi hg] at hz
  exact ⟨hi, sub_eq_zero.mp hz⟩

end CQL.Orientation
