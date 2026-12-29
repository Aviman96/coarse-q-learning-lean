module

public import CQL.Examples.RobustEscapePlane
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size of a displacement on the unit-mass plane

The historical frequencies need not equal the equilibrium frequencies.
For unit total mass we can recover the entire displacement from a
two-dimensional projection and the discrepancy in the weighted rewards.
-/

@[expose] public section

noncomputable section

namespace CQL.Cycling.Robust.Θ

variable (θ : Θ)

/-- Uniform in the center and the current unit-mass state for fixed H.
The affine projection along discrepancies gives the exact decomposition
d = LHd + (I−LH)e with e = z−d(escapeFilter z). -/
theorem escape_distance {H : State →L[ℝ] (ℝ × ℝ)}
    (hH : ∀ u, H (θ.escapeLift u) = u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ × ℝ) (z : State), (∑ i, z.1 i) = 1 →
      ‖z - θ.escapePoint p‖ ≤ C * (‖H (z - θ.escapePoint p)‖ + θ.escapeError z) := by
  let K := ContinuousLinearMap.id ℝ State - θ.escapeLift.comp H
  refine ⟨‖θ.escapeLift‖ + ‖K‖ + 1, by positivity, ?_⟩
  intro p z hz
  let d := z - θ.escapePoint p
  let e := z - θ.escapePoint (θ.escapeFilter z)
  have he : d - e = θ.escapeLift (θ.escapeFilter z - p) := by
    rw [← θ.escapePoint_sub]
    unfold d e
    abel
  have hd : θ.escapeLift (H d) + K e = d := by
    have hl : θ.escapeLift (H (d-e)) = d-e := by rw [he, hH]
    rw [map_sub, map_sub] at hl
    change θ.escapeLift (H d) + (e - θ.escapeLift (H e)) = d
    calc
      _ = θ.escapeLift (H d) - θ.escapeLift (H e) + e := by abel
      _ = d := by rw [hl, sub_add_cancel]
  rw [θ.escapeError_eq hz]
  calc
    ‖d‖ = ‖θ.escapeLift (H d) + K e‖ := congrArg norm hd.symm
    _ ≤ ‖θ.escapeLift (H d)‖ + ‖K e‖ := norm_add_le _ _
    _ ≤ ‖θ.escapeLift‖ * ‖H d‖ + ‖K‖ * ‖e‖ :=
      add_le_add (θ.escapeLift.le_opNorm _) (K.le_opNorm _)
    _ ≤ (‖θ.escapeLift‖ + ‖K‖ + 1) * (‖H d‖ + ‖e‖) := by
      linarith only [norm_nonneg (H d), norm_nonneg e,
        mul_nonneg (norm_nonneg θ.escapeLift) (norm_nonneg e),
        mul_nonneg (norm_nonneg K) (norm_nonneg (H d))]

/-- A squared distance bound in terms of planar energy. -/
theorem escape_distance_sq {H : State →L[ℝ] (ℝ × ℝ)}
    (hH : ∀ u, H (θ.escapeLift u) = u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ × ℝ) (z : State), (∑ i, z.1 i) = 1 →
      ‖z - θ.escapePoint p‖^2 ≤
        C * (planarEnergy (H (z - θ.escapePoint p)) + θ.escapeError z ^ 2) := by
  obtain ⟨C, hC, h⟩ := θ.escape_distance hH
  refine ⟨4*C^2, by positivity, ?_⟩
  intro p z hz
  let u := H (z - θ.escapePoint p)
  have hE := θ.escapeError_nonneg z
  have hq : (‖u‖ + θ.escapeError z)^2 ≤ 4 * (planarEnergy u + θ.escapeError z^2) := by
    linarith only [sq_nonneg (‖u‖ - θ.escapeError z), norm_sq_le_energy u,
      sq_nonneg (θ.escapeError z)]
  calc
    _ ≤ (C * (‖u‖ + θ.escapeError z))^2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (h p z hz)
    _ = C^2 * (‖u‖ + θ.escapeError z)^2 := mul_pow _ _ _
    _ ≤ C^2 * (4 * (planarEnergy u + θ.escapeError z^2)) :=
      mul_le_mul_of_nonneg_left hq (sq_nonneg _)
    _ = _ := by unfold u; ring

end CQL.Cycling.Robust.Θ
