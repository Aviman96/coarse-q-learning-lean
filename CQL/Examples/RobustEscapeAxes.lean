module

public import CQL.Examples.RobustEscapePlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar coordinates for the projected energy

The sum of two squares and the associated dot product are expressed
using the real pair. Norms on this product remain sup norms.
-/

@[expose] public section

noncomputable section

namespace CQL.Cycling.Robust

/-- Linear coordinates diagonalizing the adapted quadratic form. -/
def escapeAxes : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (qProj - (1/2 : ℝ) • rProj).prod ((Real.sqrt 3 / 2) • rProj)

theorem escapeAxes_apply (u : ℝ × ℝ) :
    escapeAxes u = (u.1 - u.2/2, (Real.sqrt 3 / 2) * u.2) := by
  apply Prod.ext <;> simp [escapeAxes, qProj, rProj]
  ring

theorem escapeAxes_energy (u : ℝ × ℝ) :
    (escapeAxes u).1^2 + (escapeAxes u).2^2 = planarEnergy u := by
  rw [escapeAxes_apply]
  dsimp only [planarEnergy]
  linear_combination u.2^2/4 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

theorem escapeAxes_dot (u v : ℝ × ℝ) :
    (escapeAxes u).1 * (escapeAxes v).1 + (escapeAxes u).2 * (escapeAxes v).2 =
      energySlope u v / 2 := by
  rw [escapeAxes_apply, escapeAxes_apply]
  dsimp only [energySlope]
  linear_combination u.2*v.2/4 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

/-- The transformed sup norm controls both original coordinates. -/
theorem norm_le_escapeAxes (u : ℝ × ℝ) : ‖u‖ ≤ 2 * ‖escapeAxes u‖ := by
  have ha := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_fst_le (escapeAxes u))
  have hb := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_snd_le (escapeAxes u))
  simp only [Real.norm_eq_abs, sq_abs] at ha hb
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  linarith only [ha, hb, norm_sq_le_energy u, escapeAxes_energy u]

/-- A dot-product error estimate in the product norm. -/
theorem escape_dot_bound (u v : ℝ × ℝ) :
    -2 * ‖u‖ * ‖v‖ ≤ u.1*v.1 + u.2*v.2 := by
  have ha := mul_le_mul (norm_fst_le u) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _)
  have hb := mul_le_mul (norm_snd_le u) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _)
  simp only [Real.norm_eq_abs, ← abs_mul] at ha hb
  linarith only [(abs_le.mp ha).1, (abs_le.mp hb).1]

/-- Absorb at most half the growth of the linearization. -/
theorem escapeAxes_perturbed (u v w : ℝ × ℝ) {B E : ℝ}
    (hs : 2 * planarEnergy u ≤ energySlope u v)
    (he : ‖w - escapeAxes v‖ ≤ B * (planarEnergy u + E^2))
    (hb : 2 * B * ‖escapeAxes u‖ ≤ 1/2) :
    1/2 * ((escapeAxes u).1^2 + (escapeAxes u).2^2) - 2*B*‖escapeAxes u‖*E^2 ≤
      (escapeAxes u).1*w.1 + (escapeAxes u).2*w.2 := by
  have hdot := escape_dot_bound (escapeAxes u) (w - escapeAxes v)
  simp only [Prod.fst_sub, Prod.snd_sub] at hdot
  have hrem := mul_le_mul_of_nonneg_left he (norm_nonneg (escapeAxes u))
  have hg := mul_le_mul_of_nonneg_right hb (energy_nonneg u)
  rw [escapeAxes_energy]
  linarith only [hdot, escapeAxes_dot u v, hrem, hg, hs]

end CQL.Cycling.Robust
