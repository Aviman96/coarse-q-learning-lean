module

public import CQL.Examples.RobustFocusBounds
public import CQL.Examples.CyclingRepeller
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A repelling energy sublevel for the nonlinear field

December 24, E.2(i), lines 5431 and 5484–5497. The quadratic form
x²−xy+y² used for E.1 is still adapted after the perturbation.
The strict coefficient bounds give a uniform growth rate on a local
neighborhood whose radius may depend on the primitives and sensitivity.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust

theorem energy_nonneg (u : ℝ × ℝ) : 0 ≤ planarEnergy u := by
  linarith [sq_nonneg ‖u‖, norm_sq_le_energy u]

theorem energy_le (u : ℝ × ℝ) : planarEnergy u ≤ 3 * ‖u‖^2 := by
  have ha := (sq_le_sq₀ (norm_nonneg u.1) (norm_nonneg u)).mpr (norm_fst_le u)
  have hb := (sq_le_sq₀ (norm_nonneg u.2) (norm_nonneg u)).mpr (norm_snd_le u)
  simp only [Real.norm_eq_abs, sq_abs] at ha hb
  unfold planarEnergy
  linarith [sq_nonneg (u.1+u.2)]

/-- Polarization at u+2w controls the contribution of a small error w. -/
private theorem slope_error {u w : ℝ × ℝ} (hw : ‖w‖ ≤ (1/6) * ‖u‖) :
    -planarEnergy u ≤ energySlope u w := by
  have h₁ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hw
  have h₂ : 4 * planarEnergy w ≤ planarEnergy u := by
    linarith only [h₁, energy_le w, norm_sq_le_energy u, sq_nonneg ‖u‖]
  have h₃ : 0 ≤ planarEnergy u + 2 * energySlope u w + 4 * planarEnergy w := by
    convert energy_nonneg (u + (2 : ℝ) • w) using 1
    simp [planarEnergy, energySlope]
    ring
  linarith only [h₂, h₃]

/-- Three nonnegative squares certify the strict lower bound on the
symmetric part of M in the chosen quadratic form. -/
theorem FocusBounds.slope {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : FocusBounds M) (u : ℝ × ℝ) :
    1/10 * planarEnergy u ≤
      energySlope u (M 0 0 * u.1 + M 0 1 * u.2, M 1 0 * u.1 + M 1 1 * u.2) := by
  unfold energySlope planarEnergy
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right h.first.le (sq_nonneg u.1),
    mul_le_mul_of_nonneg_right h.second.le (sq_nonneg u.2),
    mul_le_mul_of_nonneg_right h.cross.le (sq_nonneg (u.1-u.2))]

/-- A closed positive sublevel contained in the physical open square,
with a uniform lower bound on the outward derivative. -/
structure RepellingLevel (F : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  inside : ∀ q, planarEnergy (q-p) ≤ ε → q ∈ Square
  expands : ∀ q, planarEnergy (q-p) ≤ ε →
    planarEnergy (q-p) ≤ energySlope (q-p) (F q)

namespace Θ

variable (θ : Θ) {β : Sensitivity} {p : ℝ × ℝ}

theorem slope_derivative (hp : θ.field β p = 0)
    (h : FocusBounds (θ.focusMatrix p)) (hβ : (40 : ℝ) ≤ β) (u : ℝ × ℝ) :
    2 * planarEnergy u ≤ energySlope u (fderiv ℝ (θ.field β) p u) := by
  rw [θ.field_derivative_apply hp]
  have hs := mul_le_mul_of_nonneg_left (h.slope u) (show (0 : ℝ) ≤ β from β.property)
  have he := mul_le_mul_of_nonneg_right hβ (energy_nonneg u)
  unfold energySlope planarEnergy at *
  dsimp only at hs ⊢
  linear_combination hs + he / 10

/-- On a neighborhood of p the nonlinear remainder costs at most one
unit of the two-unit lower bound at the derivative. -/
theorem slope_neighborhood (hp : θ.field β p = 0)
    (h : FocusBounds (θ.focusMatrix p)) (hβ : (40 : ℝ) ≤ β) :
    ∀ᶠ q in 𝓝 p, planarEnergy (q-p) ≤ energySlope (q-p) (θ.field β q) := by
  have hF := (θ.hasFDerivAt_field hp).differentiableAt.hasFDerivAt
  filter_upwards [hF.isLittleO.bound (show (0:ℝ) < 1/6 by norm_num)] with q hq
  rw [hp, sub_zero] at hq
  have herr := slope_error hq
  have hs := θ.slope_derivative hp h hβ (q-p)
  have he : energySlope (q-p) (θ.field β q - fderiv ℝ (θ.field β) p (q-p)) =
      energySlope (q-p) (θ.field β q) -
      energySlope (q-p) (fderiv ℝ (θ.field β) p (q-p)) := by
    simp [energySlope]
    ring
  rw [he] at herr
  linarith only [hs, herr]

theorem repelling_level (hp : θ.field β p = 0)
    (h : FocusBounds (θ.focusMatrix p)) (hβ : (40 : ℝ) ≤ β) :
    ∃ ε : ℝ, RepellingLevel (θ.field β) p ε := by
  have hD : Square ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds (θ.mem_of_field_zero hp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hD (θ.slope_neighborhood hp h hβ))
  have hs (q : ℝ × ℝ) (hq : planarEnergy (q-p) ≤ r^2/4) : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
    linarith only [hq, norm_sq_le_energy (q-p), sq_pos_of_pos hr]
  exact ⟨r^2/4, by positivity, fun q hq => (hball (hs q hq)).1,
    fun q hq => (hball (hs q hq)).2⟩

end Θ

end CQL.Cycling.Robust
