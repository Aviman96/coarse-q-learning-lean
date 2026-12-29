module

public import CQL.Math.TransitionDensity
public import CQL.Math.CoordinateCutoff
import Mathlib.Tactic.Linarith

/-!
# Local integral identity for a bounded displacement of the identity

Truncate the displacement only at points whose image lies outside the
support of the target density. The bound also applies to every scalar
multiple of the displacement between zero and one.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι] {F : Space ι → Space ι} {B δ : ℝ}

theorem close_to_identity (hB : ∀ x, ‖x - F x‖ ≤ B) (x : Space ι) :
    ‖x‖ ≤ ‖F x‖ + B :=
  (norm_le_norm_sub_add x (F x)).trans (by rw [add_comm]; exact add_le_add le_rfl (hB x))

private def truncated (M : ℝ) (F : Space ι → Space ι) (x : Space ι) :=
  x - cutoff M x • (x - F x)

private theorem trunc_bound (hB : ∀ x, ‖x - F x‖ ≤ B) (M : ℝ) (x : Space ι) :
    ‖x - truncated M F x‖ ≤ B := by
  have hc := cutoff_mem M x
  rw [truncated, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hc.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans (hB x)

private theorem trunc_smooth (hF : ContDiff ℝ ∞ F) (M : ℝ) :
    ContDiff ℝ ∞ (truncated M F) :=
  contDiff_id.sub ((cutoff_smooth M).smul (contDiff_id.sub hF))

private theorem trunc_agree (hM : 0 ≤ M) {x : Space ι} (hx : ‖x‖ < M) :
    truncated M F =ᶠ[𝓝 x] F := by
  filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds hx)] with y hy
  rw [truncated, cutoff_one hM (le_of_lt hy), one_smul, sub_sub_cancel]

private theorem trunc_compact (a : Transition δ) (hM : 0 ≤ M) (i : ι) :
    HasCompactSupport (rows (a.lift ∘ truncated M F) i - rows a.lift i) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space ι) (M + 1))
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_contra! h
  have he : truncated M F x = x := by rw [truncated, cutoff_zero hM h, zero_smul, sub_zero]
  apply hx
  simp only [Pi.sub_apply, rows, Function.comp_apply, he, sub_self]

theorem localized_integral (hF : ContDiff ℝ ∞ F) (hB : ∀ x, ‖x - F x‖ ≤ B)
    (a : Transition δ) (hd : 0 < δ) :
    Integrable (fun x => jac a.lift (F x) * jac F x) ∧
    (∫ x, jac a.lift (F x) * jac F x) = ∫ y : Space ι, jac a.lift y := by
  let M := δ + B + 1
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hM : 0 ≤ M := by unfold M; linarith
  have hT := trunc_smooth hF M
  have hz (G : Space ι → Space ι) (b : ∀ x, ‖x - G x‖ ≤ B) (x : Space ι)
      (hx : M ≤ ‖x‖) : jac a.lift (G x) = 0 := by
    by_contra h
    have hc := a.supported hd (show G x ∈ Function.support (jac a.lift) from h)
    rw [mem_closedBall, dist_zero_right] at hc
    unfold M at hx
    linarith [close_to_identity b x]
  have he : (fun x => jac a.lift (F x) * jac F x) = jac (a.lift ∘ truncated M F) := by
    funext x
    rw [jac_comp hT a.smooth_lift]
    rcases lt_or_ge ‖x‖ M with hx | hx
    · have h := trunc_agree (F := F) hM hx
      rw [(show ∀ᶠ y in 𝓝 x, truncated M F y = F y from h).self_of_nhds]
      unfold jac
      rw [h.fderiv_eq (𝕜 := ℝ)]
    · rw [hz F hB x hx, hz _ (trunc_bound hB M) x hx, zero_mul, zero_mul]
  have hi := integral_jac_eq (a.smooth_lift.comp hT) a.smooth_lift
    (trunc_compact a hM) (a.integrable hd)
  rwa [← he] at hi

end CQL.Orientation
