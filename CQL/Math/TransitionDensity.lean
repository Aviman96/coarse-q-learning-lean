module

public import CQL.Math.TransitionSlope
public import CQL.Math.JacobianMaps

/-!
# A positive Jacobian integral supported in a small ball

All coordinate functions use the same transition. The resulting
Jacobian is the product of their slopes, including at the origin.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation.Transition
open MeasureTheory Set Metric
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {δ : ℝ} (a : Transition δ)

def lift (x : Space ι) : Space ι := fun i => a.f (x i)

theorem smooth_lift : ContDiff ℝ ∞ (a.lift (ι := ι)) :=
  contDiff_pi.mpr fun i => a.smooth.comp (contDiff_apply ℝ (fun _ : ι => ℝ) i)

theorem jac_lift (x : Space ι) : jac a.lift x = ∏ i, deriv a.f (x i) := by
  classical
  have he : matrix (rows a.lift) x = Matrix.diagonal (fun i => deriv a.f (x i)) := by
    ext i j
    have d := ((a.smooth.differentiable (by simp) (x i)).hasDerivAt
      ).comp_hasFDerivAt (𝕜 := ℝ) (f := fun y : Space ι => y i) x
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) i x)
    change fderiv ℝ (a.f ∘ fun y : Space ι => y i) x (axis j) = _
    rw [d.fderiv, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    by_cases h : i = j
    · subst j
      simp [axis]
    · rw [axis, Pi.single_eq_of_ne h, mul_zero, Matrix.diagonal_apply_ne _ h]
  rw [← density_rows a.smooth_lift]
  exact (congrArg Matrix.det he).trans Matrix.det_diagonal

theorem nonneg : 0 ≤ jac (a.lift (ι := ι)) := by
  intro x
  rw [jac_lift]
  exact Finset.prod_nonneg fun _ _ => a.mono.deriv_nonneg

theorem supported (hd : 0 < δ) :
    Function.support (jac (a.lift (ι := ι))) ⊆ closedBall 0 δ := by
  intro x hx
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hd.le]
  intro i
  rw [Real.norm_eq_abs]
  by_contra! h
  apply hx
  rw [jac_lift]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (a.flat _ h)

theorem compact (hd : 0 < δ) : HasCompactSupport (jac (a.lift (ι := ι))) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (a.supported hd)

theorem integrable (hd : 0 < δ) : Integrable (jac (a.lift (ι := ι))) :=
  (jac_continuous a.smooth_lift).integrable_of_hasCompactSupport (a.compact hd)

theorem integral_pos (hd : 0 < δ) : 0 < ∫ x : Space ι, jac a.lift x := by
  apply (jac_continuous a.smooth_lift).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (a.compact hd) a.nonneg (x := 0)
  rw [jac_lift]
  exact (Finset.prod_pos fun _ _ => a.slope).ne'

end CQL.Orientation.Transition
