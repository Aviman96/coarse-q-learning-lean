module

public import CQL.Projection.GraphLift
public import CQL.Projection.IsolatedPerturbations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The polynomial substitute for the graph Jacobian

In the first derivative row it suffices to substitute the new variable
for the exponential on the graph. The equality of determinants is
only asserted there. A regular zero before lifting stays regular.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation Function
open scoped ContDiff

variable {ι A : Type*} [Fintype ι]

theorem stack_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : E → Space ι} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x u : E) :
    fderiv ℝ (fun y => stack (f y) (g y)) x u =
      stack (fderiv ℝ f x u) (fderiv ℝ g x u) := by
  funext k
  have he := (stack_smooth hf hg).differentiable (by simp) x
  have hp := congrArg (fun m : E →L[ℝ] ℝ => m u) (fderiv_apply he (i := k))
  refine hp.symm.trans ?_
  cases k with
  | none => rfl
  | some i =>
    change fderiv ℝ (fun y => g y i) x u = fderiv ℝ g x u i
    rw [fderiv_apply (hg.differentiable (by simp) x)]
    rfl

theorem graph_deriv (i : ι) (x v : Space ι) :
    fderiv ℝ (graph i) x v = stack (Real.exp (x i) * v i) v := by
  rw [show graph i = fun x => stack (Real.exp (x i)) (id x) from rfl,
    stack_deriv ((contDiff_apply ℝ (fun _ : ι => ℝ) i).exp) contDiff_id]
  have hd := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i x
  rw [hd.exp.fderiv, fderiv_id]
  rfl

def sectionMap (L : Up ι → ℝ) (F : Up ι → Space ι) (z : Up ι) : Up ι :=
  stack (L z) (F z)

theorem graph_regular (i : ι) {F : Up ι → Space ι} (hF : ContDiff ℝ ∞ F)
    {x : Space ι} (h : jac (F ∘ graph i) x ≠ 0) :
    jac (sectionMap (level i) F) (graph i x) ≠ 0 := by
  apply (jac_iff _ _).mpr
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (sectionMap (level i) F) (graph i x)).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℝ (sectionMap (level i) F) (graph i x) v = 0 at hv
  unfold sectionMap at hv
  rw [stack_deriv (level_smooth i) hF, stack_zero, level_deriv] at hv
  have he : fderiv ℝ (graph i) x (tail v) = v := by
    rw [graph_deriv]
    have h₀ : v none = Real.exp (x i) * tail v i := sub_eq_zero.mp hv.1
    rw [← h₀, stack_eta]
  have hz : fderiv ℝ (F ∘ graph i) x (tail v) = 0 := by
    rw [fderiv_comp _ (hF.differentiable (by simp) _) ((graph_smooth i).differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, he]
    exact hv.2
  have htail := (jac_iff _ _).mp h (hz.trans (map_zero _).symm)
  rw [htail, map_zero] at he
  exact he.symm

variable [DecidableEq ι]

def graphMatrix (i : ι) (F : Up ι → Space ι) (z : Up ι) :
    Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun r j => match r with
    | none => axis j none - z none * axis j (some i)
    | some k => part (fun w => F w k) j z

def substitute (i : ι) (F : Up ι → Space ι) (z : Up ι) : ℝ :=
  (graphMatrix i F z).det

theorem substitute_family (i : ι) {F : A → Up ι → Space ι} {e : List (Option ι)}
    (h : ∀ k, Family e (fun a z => F a z k)) :
    Family e (fun a z => substitute i (F a) z) := by
  apply Family.determinant (m := fun a => graphMatrix i (F a))
  intro r j
  cases r with
  | none => exact (Family.const _).sub ((Family.coord none).mul (Family.const _))
  | some k => exact (h k).partial j

theorem substitute_eq (i : ι) {F : Up ι → Space ι} (hF : ContDiff ℝ ∞ F)
    {z : Up ι} (hz : level i z = 0) :
    substitute i F z = jac (sectionMap (level i) F) z := by
  have hs : ContDiff ℝ ∞ (sectionMap (level i) F) := stack_smooth (level_smooth i) hF
  rw [← density_rows hs]
  apply congrArg Matrix.det
  ext r j
  cases r with
  | none =>
    change axis j none - z none * axis j (some i) = fderiv ℝ (level i) z (axis j)
    rw [level_deriv, sub_eq_zero.mp hz]
  | some k => rfl

end CQL.Projection
