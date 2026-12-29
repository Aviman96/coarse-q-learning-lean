module

public import CQL.Projection.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A coercive cut without extra exponentials

For positive ε the cut is negative near infinity, even when the
unscaled determinant has superpolynomial growth.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.Orientation
open scoped ContDiff

variable {ι A : Type*} [Fintype ι] {H : Space ι → ℝ} {s ε : ℝ}

def cutWeight (H : Space ι → ℝ) (z : Space ι) := (1 + H z ^ 2) * (1 + sq z)
def ratio (H : Space ι → ℝ) (s : ℝ) (z : Space ι) := s * H z / cutWeight H z
def barrier (H : Space ι → ℝ) (s ε : ℝ) (z : Space ι) := s * H z - ε * cutWeight H z

theorem cutWeight_pos (H : Space ι → ℝ) (z : Space ι) : 0 < cutWeight H z :=
  mul_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
    (add_pos_of_pos_of_nonneg one_pos (squares_nonneg _))

theorem cutWeight_smooth (h : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (cutWeight H) :=
  (contDiff_const.add (h.pow 2)).mul
    (contDiff_const.add ((Family.squares (e := [])).smooth ()))

theorem ratio_smooth (h : ContDiff ℝ ∞ H) (s : ℝ) : ContDiff ℝ ∞ (ratio H s) :=
  (contDiff_const.mul h).div (cutWeight_smooth h) (fun z => (cutWeight_pos H z).ne')

theorem barrier_smooth (h : ContDiff ℝ ∞ H) (s ε : ℝ) : ContDiff ℝ ∞ (barrier H s ε) :=
  (contDiff_const.mul h).sub (contDiff_const.mul (cutWeight_smooth h))

theorem barrier_factor (H : Space ι → ℝ) (s ε : ℝ) (z : Space ι) :
    barrier H s ε z = cutWeight H z * (ratio H s z - ε) := by
  rw [barrier,ratio,mul_sub,mul_div_cancel₀ _ (cutWeight_pos H z).ne',mul_comm ε]

theorem barrier_zero {z : Space ι} : barrier H s ε z = 0 ↔ ratio H s z = ε := by
  rw [barrier_factor, mul_eq_zero, or_iff_right (cutWeight_pos H z).ne', sub_eq_zero]

theorem barrier_pos {z : Space ι} : 0 < barrier H s ε z ↔ ε < ratio H s z := by
  rw [barrier_factor,mul_pos_iff_of_pos_left (cutWeight_pos H z),sub_pos]

theorem barrier_sign {z : Space ι} (hε : 0 < ε) (hz : 0 < barrier H s ε z) :
    0 < s * H z :=
  lt_trans (mul_pos hε (cutWeight_pos H z)) (sub_pos.mp hz)

theorem barrier_far (H : Space ι → ℝ) (hs : s = 1 ∨ s = -1) (hε : 0 < ε)
    (z : Space ι) (hz : ε⁻¹ + 1 < ‖z‖) : barrier H s ε z < 0 := by
  have he : 0 < ε⁻¹ := inv_pos.mpr hε
  have hb : (ε⁻¹ + 1)^2 < sq z :=
    lt_of_not_ge fun h => hz.not_ge (norm_le_of_sq _ (by linarith) h)
  have hc : ε⁻¹ < 1 + sq z := by nlinarith [sq_nonneg ε⁻¹]
  have hd : 1 < ε * (1 + sq z) := by
    simpa only [mul_inv_cancel₀ hε.ne'] using mul_lt_mul_of_pos_left hc hε
  have hv : s * H z ≤ 1 + H z ^ 2 := by
    rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (H z + 1),sq_nonneg (H z - 1)]
  have hw := mul_lt_mul_of_pos_left hd
    (show 0 < 1 + H z ^ 2 from add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))
  rw [mul_one] at hw
  rw [barrier,cutWeight,sub_neg]
  exact (hv.trans_lt hw).trans_eq (by ring)

theorem barrier_deriv (hH : ContDiff ℝ ∞ H) {z : Space ι} (hz : barrier H s ε z = 0) :
    fderiv ℝ (barrier H s ε) z = cutWeight H z • fderiv ℝ (ratio H s) z := by
  have h := ((cutWeight_smooth hH).differentiable (by simp) z).hasFDerivAt.mul
    (((ratio_smooth hH s).differentiable (by simp) z).hasFDerivAt.sub_const ε)
  rw [funext (barrier_factor H s ε)]
  simpa only [Pi.mul_def, barrier_zero.mp hz, sub_self, zero_smul,add_zero] using h.fderiv

theorem Family.barrier {e : List ι} {f : A → Space ι → ℝ} (hf : Family e f) (s ε : A → ℝ) :
    Family e (fun a => Projection.barrier (f a) (s a) (ε a)) :=
  ((Family.coeff s).mul hf).sub ((Family.coeff ε).mul
    (((Family.const 1).add (hf.pow 2)).mul ((Family.const 1).add Family.squares)))

end CQL.Projection
