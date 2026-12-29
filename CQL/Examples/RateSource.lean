module

public import CQL.Examples.RobustEscapeInnovation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outward projection at any positive lower bound on the growth rate

For E.1(v) the rate can be arbitrarily small. We measure the projected
position in the original coordinates and divide only the raw increment by
the lower bound. Equilibrium, derivatives and frequencies are unchanged.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace CQL.Cycling.Robust

/-- A quantitative condition on the true derivative at a single root. -/
structure RateSource (θ : Θ) (β : Sensitivity) (p : ℝ × ℝ) (s : ℝ) : Prop where
  stationary : θ.field β p = 0
  positive : 0 < s
  small : s ≤ 1
  outward : ∀ u, 2 * s * planarEnergy u ≤ energySlope u (fderiv ℝ (θ.field β) p u)

/-- Apply this map to increments, with the original escape map for positions. -/
def Θ.rateMap (θ : Θ) (β : Sensitivity) (p : ℝ × ℝ) (s : ℝ) :
    State →L[ℝ] (ℝ × ℝ) := s⁻¹ • θ.escapeMap β p

namespace RateSource
variable {θ : Θ} {β : Sensitivity} {p : ℝ × ℝ} {s : ℝ} (h : RateSource θ β p s)
include h

theorem invertible : ((θ.escapeDerivative β p).comp θ.escapeLift).IsInvertible := by
  let A := (θ.escapeDerivative β p).comp θ.escapeLift
  have hi : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    by_contra hn
    have hs := h.outward u
    have he : fderiv ℝ (θ.field β) p u = -u := by
      rw [θ.field_derivative_escape β (θ.mem_of_field_zero h.stationary)]
      change A u - u = -u
      change A u = 0 at hu
      rw [hu, zero_sub]
    rw [he] at hs
    have hneg : energySlope u (-u) = -2 * planarEnergy u := by
      simp [energySlope, planarEnergy]
      ring
    have hp := energy_pos hn
    linarith only [hs, hneg, hp, mul_pos h.positive hp]
  have hb : Function.Bijective A.toLinearMap := ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv, rfl⟩

private theorem scaled_outward (u : ℝ × ℝ) :
    2 * planarEnergy u ≤ energySlope u (s⁻¹ • fderiv ℝ (θ.field β) p u) := by
  have slope (v : ℝ × ℝ) : energySlope u (s⁻¹ • v) = s⁻¹ * energySlope u v := by
    simp [energySlope]
    ring
  rw [slope, le_inv_mul_iff₀ h.positive]
  linarith only [h.outward u]

theorem radial :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : State, (∑ i, z.1 i) = 1 → ‖z - θ.escapePoint p‖ < δ →
        let w := θ.escapeMap β p (z - θ.escapePoint p)
        let v := θ.rateMap β p s (sufficientDrift θ.tree β z)
        1/2 * (w.1^2 + w.2^2) - C * ‖w‖ * θ.escapeError z^2 ≤
          w.1*v.1 + w.2*v.2 := by
  obtain ⟨B,hB,hR⟩ := θ.escapeMap_remainder h.stationary h.invertible
  let D := s⁻¹ * B
  have hi := inv_pos.mpr h.positive
  have hd : 0 < D := mul_pos hi hB
  have hc : Continuous (fun z : State => 2 * D * ‖θ.escapeMap β p (z - θ.escapePoint p)‖) :=
    continuous_const.mul ((θ.escapeMap β p).continuous.comp
      (continuous_id.sub continuous_const)).norm
  have hs : ∀ᶠ z in 𝓝 (θ.escapePoint p), 2 * D * ‖θ.escapeMap β p (z - θ.escapePoint p)‖ < 1/2 :=
    hc.continuousAt.eventually_lt_const (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hR hs)
  refine ⟨2 * D, by positivity, δ, hδ, ?_⟩
  intro z hm hz
  have hpair := hball (show z ∈ Metric.ball (θ.escapePoint p) δ by
    rwa [Metric.mem_ball, dist_eq_norm])
  let u := θ.escapeProjection β p (z - θ.escapePoint p)
  apply escapeAxes_perturbed u _ _ (h.scaled_outward u) _ hpair.2.le
  rw [map_smul, Θ.rateMap, smul_apply, ← smul_sub,
    norm_smul, Real.norm_of_nonneg hi.le]
  unfold D
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hpair.1 hm) hi.le

end RateSource

end CQL.Cycling.Robust
