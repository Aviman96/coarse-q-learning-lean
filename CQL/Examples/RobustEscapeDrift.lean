module

public import CQL.Examples.RobustEscapeProjection
public import CQL.Examples.RobustEscapeDistance
public import CQL.Examples.RobustEscapeAxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An outward estimate on the actual two-coordinate projected drift

The magnitude of the transformed remainder is locally bounded by a
constant times the sum of the planar energy and squared discrepancy.
Shrink the state neighborhood to absorb the planar contribution.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL.Cycling.Robust.Θ

variable (θ : Θ) {β : Sensitivity} {p : ℝ × ℝ}

/-- The fixed linear map applied to centered sufficient statistics. -/
def escapeMap (β : Sensitivity) (p : ℝ × ℝ) : State →L[ℝ] (ℝ × ℝ) :=
  escapeAxes.comp (θ.escapeProjection β p)

theorem escapeMap_energy (β : Sensitivity) (p : ℝ × ℝ) (v : State) :
    (θ.escapeMap β p v).1^2 + (θ.escapeMap β p v).2^2 =
      planarEnergy (θ.escapeProjection β p v) :=
  escapeAxes_energy _

theorem escapeMap_remainder (hp : θ.field β p = 0)
    (hi : ((θ.escapeDerivative β p).comp θ.escapeLift).IsInvertible) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 (θ.escapePoint p), (∑ i, z.1 i) = 1 →
      let u := θ.escapeProjection β p (z - θ.escapePoint p)
      ‖θ.escapeMap β p (sufficientDrift θ.tree β z) - escapeAxes (fderiv ℝ (θ.field β) p u)‖ ≤
        B * (planarEnergy u + θ.escapeError z^2) := by
  obtain ⟨K, hK, hr⟩ := θ.escapeProjection_remainder hp hi
  obtain ⟨C, hC, hd⟩ := θ.escape_distance_sq (θ.escapeProjection_lift hi)
  refine ⟨(‖escapeAxes‖ + 1) * K * C, by positivity, ?_⟩
  filter_upwards [hr] with z hz
  intro hm u
  let v := θ.escapeProjection β p (sufficientDrift θ.tree β z) - fderiv ℝ (θ.field β) p u
  have he : θ.escapeMap β p (sufficientDrift θ.tree β z) -
      escapeAxes (fderiv ℝ (θ.field β) p u) = escapeAxes v :=
    (map_sub escapeAxes (θ.escapeProjection β p (sufficientDrift θ.tree β z))
      (fderiv ℝ (θ.field β) p u)).symm
  rw [he]
  calc
    ‖escapeAxes v‖ ≤ ‖escapeAxes‖ * ‖v‖ := escapeAxes.le_opNorm v
    _ ≤ (‖escapeAxes‖ + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg v)
    _ ≤ (‖escapeAxes‖ + 1) * (K * ‖z - θ.escapePoint p‖^2) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ (‖escapeAxes‖ + 1) * (K * (C * (planarEnergy u + θ.escapeError z^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd p z hm) hK.le) (by positivity)
    _ = _ := by ring

/-- ODE-free directional estimate for a single stochastic update.
The loss depends quadratically on the three affine discrepancies. -/
theorem escape_drift (hp : θ.field β p = 0)
    (h : FocusBounds (θ.focusMatrix p)) (hβ : (40 : ℝ) ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : State, (∑ i, z.1 i) = 1 → ‖z - θ.escapePoint p‖ < δ →
        let w := θ.escapeMap β p (z - θ.escapePoint p)
        let v := θ.escapeMap β p (sufficientDrift θ.tree β z)
        1/2 * (w.1^2 + w.2^2) - C * ‖w‖ * θ.escapeError z^2 ≤
          w.1*v.1 + w.2*v.2 := by
  obtain ⟨B, hB, hR⟩ := θ.escapeMap_remainder hp (θ.escape_invertible hp h hβ)
  have hc : Continuous (fun z : State => 2 * B * ‖θ.escapeMap β p (z - θ.escapePoint p)‖) :=
    continuous_const.mul ((θ.escapeMap β p).continuous.comp
      (continuous_id.sub continuous_const)).norm
  have hs : ∀ᶠ z in 𝓝 (θ.escapePoint p), 2 * B * ‖θ.escapeMap β p (z - θ.escapePoint p)‖ < 1/2 :=
    hc.continuousAt.eventually_lt_const (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hR hs)
  refine ⟨2 * B, by positivity, δ, hδ, ?_⟩
  intro z hm hz
  have hpair := hball (show z ∈ Metric.ball (θ.escapePoint p) δ by
    rwa [Metric.mem_ball, dist_eq_norm])
  exact escapeAxes_perturbed (θ.escapeProjection β p (z - θ.escapePoint p)) _ _
    (θ.slope_derivative hp h hβ _) (hpair.1 hm) hpair.2.le

end CQL.Cycling.Robust.Θ

namespace CQL.Cycling.Robust

/-- Local outward growth at the actual lifted root, in sufficient
statistics. The two positive constants can depend on θ, β and p. -/
structure EscapeBounds (θ : Θ) (β : Sensitivity) (p : ℝ × ℝ) : Prop where
  stationary : θ.field β p = 0
  invertible : ((θ.escapeDerivative β p).comp θ.escapeLift).IsInvertible
  radial : ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ z : State, (∑ i, z.1 i) = 1 → ‖z - θ.escapePoint p‖ < δ →
      let w := θ.escapeMap β p (z - θ.escapePoint p)
      let v := θ.escapeMap β p (sufficientDrift θ.tree β z)
      1/2 * (w.1^2 + w.2^2) - C * ‖w‖ * θ.escapeError z^2 ≤
        w.1*v.1 + w.2*v.2

namespace EscapeBounds

variable {θ : Θ} {β : Sensitivity} {p : ℝ × ℝ} (h : EscapeBounds θ β p)

include h

theorem root : θ.escapePoint p ∈ sufficientStateDomain Classes ∧
    sufficientDrift θ.tree β (θ.escapePoint p) = 0 :=
  ⟨θ.escapePoint_mem (θ.mem_of_field_zero h.stationary), θ.sufficientDrift_escapePoint h.stationary⟩

theorem lift (u : ℝ × ℝ) : θ.escapeProjection β p (θ.escapeLift u) = u :=
  θ.escapeProjection_lift h.invertible u

theorem projected_AB :
    θ.escapeProjection β p (escapeOutcome 0 θ.u - escapeOutcome 1 θ.v) = (1/θ.a, 0) := by
  rw [θ.escapeOutcome_AB, h.lift]

theorem projected_BC :
    θ.escapeProjection β p (escapeOutcome 2 θ.z - escapeOutcome 1 θ.w) = (0, 1/θ.b) := by
  rw [θ.escapeOutcome_BC, h.lift]

/-- All unit-mass states, without a positivity or local condition. -/
theorem distance : ∃ C : ℝ, 0 < C ∧ ∀ z : State, (∑ i, z.1 i) = 1 →
    ‖z - θ.escapePoint p‖ ≤ C * (‖θ.escapeMap β p (z - θ.escapePoint p)‖ + θ.escapeError z) := by
  obtain ⟨C, hC, hD⟩ := θ.escape_distance h.lift
  refine ⟨C*2, by positivity, ?_⟩
  intro z hm
  refine (hD p z hm).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  change _ ≤ 2 * (‖escapeAxes (θ.escapeProjection β p (z - θ.escapePoint p))‖ + θ.escapeError z)
  linarith only [norm_le_escapeAxes (θ.escapeProjection β p (z - θ.escapePoint p)),
    θ.escapeError_nonneg z]

/-- The projected drift also admits an upper bound with a quadratic
discrepancy loss. In particular there is no linear transverse term. -/
theorem growth : ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ z : State, (∑ i, z.1 i) = 1 → ‖z - θ.escapePoint p‖ < δ →
      ‖θ.escapeMap β p (sufficientDrift θ.tree β z)‖ ≤
        C * (‖θ.escapeMap β p (z - θ.escapePoint p)‖ + θ.escapeError z^2) := by
  obtain ⟨B,hB,hr⟩ := θ.escapeMap_remainder h.stationary h.invertible
  let L := escapeAxes.comp (fderiv ℝ (θ.field β) p)
  have hc : Continuous (fun z : State => ‖θ.escapeProjection β p (z - θ.escapePoint p)‖) :=
    ((θ.escapeProjection β p).continuous.comp (continuous_id.sub continuous_const)).norm
  have hu : ∀ᶠ z in 𝓝 (θ.escapePoint p), ‖θ.escapeProjection β p (z - θ.escapePoint p)‖ < 1 :=
    hc.continuousAt.eventually_lt_const (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hr hu)
  refine ⟨6*B + 2*‖L‖, by positivity, δ, hδ, ?_⟩
  intro z hm hz
  have ht := hball (show z ∈ Metric.ball (θ.escapePoint p) δ by
    rwa [Metric.mem_ball, dist_eq_norm])
  let u := θ.escapeProjection β p (z - θ.escapePoint p)
  let v := θ.escapeMap β p (sufficientDrift θ.tree β z)
  have hrem : ‖v - L u‖ ≤ B * (planarEnergy u + θ.escapeError z^2) := ht.1 hm
  have he : planarEnergy u ≤ 6 * ‖escapeAxes u‖ := by
    have hsq : ‖u‖^2 ≤ ‖u‖ := sq_le (norm_nonneg _) ht.2.le
    linarith only [energy_le u, hsq, norm_le_escapeAxes u]
  change ‖v‖ ≤ (6*B + 2*‖L‖) * (‖escapeAxes u‖ + θ.escapeError z^2)
  linarith only [norm_le_norm_sub_add v (L u), hrem, L.le_opNorm u,
    mul_le_mul_of_nonneg_left he hB.le,
    mul_le_mul_of_nonneg_left (norm_le_escapeAxes u) (norm_nonneg L),
    mul_nonneg hB.le (sq_nonneg (θ.escapeError z)),
    mul_nonneg (norm_nonneg L) (sq_nonneg (θ.escapeError z))]

end EscapeBounds

theorem Θ.escape_bounds (θ : Θ) {β : Sensitivity} {p : ℝ × ℝ}
    (hp : θ.field β p = 0) (h : FocusBounds (θ.focusMatrix p)) (hβ : (40 : ℝ) ≤ β) :
    EscapeBounds θ β p :=
  ⟨hp, θ.escape_invertible hp h hβ, θ.escape_drift hp h hβ⟩

/-- A single relatively open parameter neighborhood and a single
inclusive finite tail for the E.2 deterministic escape estimates. -/
theorem uniform_escape_drift :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        (∃! V, IsSVE θ.tree β V) ∧
        ∀ V, IsSVE θ.tree β V → EscapeBounds θ β (shares β V) := by
  obtain ⟨U, hU, hplus, b, hb, hall⟩ := uniform_focus_bounds
  refine ⟨U, hU, hplus, b, hb, ?_⟩
  intro θ hθ β hβ
  obtain ⟨hu, ht, hB⟩ := hall θ hθ β hβ
  exact ⟨hu, fun V hV => θ.escape_bounds (θ.zero_of_sve hV) (hB _ (θ.zero_of_sve hV)) ht⟩

end CQL.Cycling.Robust
