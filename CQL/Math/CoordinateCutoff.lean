module

public import CQL.Math.JacobianRows
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-!
# A smooth cutoff on the sup norm ball

Take a product of scalar functions of the squared coordinates. This
avoids differentiating the sup norm on a tie.
-/

@[expose] public section
noncomputable section
namespace CQL.Orientation
open Real Metric
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {M : ℝ}

def cutoff (M : ℝ) (x : Space ι) : ℝ :=
  ∏ i, smoothTransition ((M + 1)^2 - (x i)^2)

theorem cutoff_smooth (M : ℝ) : ContDiff ℝ ∞ (cutoff (ι := ι) M) := by
  have ht : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact contDiff_prod fun i _ =>
    ht.comp (contDiff_const.sub ((contDiff_apply ℝ (fun _ : ι => ℝ) i).pow 2))

theorem cutoff_mem (M : ℝ) (x : Space ι) : cutoff M x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => smoothTransition.nonneg _),
    Finset.prod_le_one₀ (fun _ _ => smoothTransition.nonneg _)
      (fun _ _ => smoothTransition.le_one _)⟩

theorem cutoff_one (hM : 0 ≤ M) {x : Space ι} (hx : ‖x‖ ≤ M) : cutoff M x = 1 := by
  apply Finset.prod_eq_one
  intro i _
  apply smoothTransition.one_of_one_le
  have hi := (pi_norm_le_iff_of_nonneg hM).mp hx i
  rw [Real.norm_eq_abs, abs_le] at hi
  nlinarith [sq_le_sq' hi.1 hi.2]

theorem cutoff_zero (hM : 0 ≤ M) {x : Space ι} (hx : M + 1 < ‖x‖) : cutoff M x = 0 := by
  classical
  have hn := not_le.mpr hx
  rw [pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ M + 1), not_forall] at hn
  obtain ⟨i, hi⟩ := hn
  rw [Real.norm_eq_abs, not_le] at hi
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr (sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith : 0 ≤ M + 1)]; exact hi.le))

end CQL.Orientation
