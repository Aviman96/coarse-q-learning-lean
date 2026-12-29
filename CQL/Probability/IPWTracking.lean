module

public import CQL.Probability.IPWBounds
public import CQL.Dynamics.SmoothFields
public import CQL.Equilibrium.Derivatives
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tracking along a bounded valuation path

A compact ball contains both the realized and the corrected sequences.
A single Lipschitz constant there suffices for the two approximation
estimates. No limiting policy is used.
-/

@[expose] public section
noncomputable section
namespace CQL.Probability.IPW

open Set Filter
open scoped Topology NNReal

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

theorem fast_tracking (v u : ℕ → Valuation S) {B : ℝ} (_hB : 0 ≤ B)
    (hv : ∀ k, ‖v k‖ ≤ B) (hu : ∀ k, ‖u k‖ ≤ B)
    (hc : Tendsto (fun k => v k - u k) atTop (𝓝 0))
    (hi : ∀ k, ‖u (k+1) - u k‖ ≤ scale k * B)
    (s : S) (z I : ℕ → ℝ)
    (hz : ∀ k, z (k+1) = z k + fast k * (I k - z k))
    (hp : Series (fun k => fast k * (I k - propensity T β (v k) s))) :
    Tendsto (fun k => z k - propensity T β (v k) s) atTop (𝓝 0) := by
  let K := Metric.closedBall (0 : Valuation S) B
  have vu (k : ℕ) : v k ∈ K := by simpa [K, Metric.mem_closedBall] using hv k
  have uu (k : ℕ) : u k ∈ K := by simpa [K, Metric.mem_closedBall] using hu k
  obtain ⟨L,hL⟩ := (contDiff_propensity T β).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : Valuation S) B) (isCompact_closedBall _ _)
  have bound {x y : Valuation S} (hx : x ∈ K) (hy : y ∈ K) :
      ‖propensity T β x s - propensity T β y s‖ ≤ (L : ℝ) * ‖x - y‖ := by
    refine (norm_le_pi_norm (propensity T β x - propensity T β y) s).trans ?_
    simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy
  let p := fun k => fast k * (I k - propensity T β (v k) s)
  obtain ⟨a, ha⟩ := hp
  refine track z (fun k => propensity T β (u k) s) _ (partialSum p) ha ?_ ?_ ?_
  · intro k
    rw [hz, partial_step]
    dsimp [p]
    ring
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => bound (vu k) (uu k))
      (by simpa using hc.norm.const_mul (L : ℝ))
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g := fun k => (L : ℝ) * B * (scale k / fast k)) (fun k => ?_) ?_
    · rw [norm_div, Real.norm_eq_abs (fast k), abs_of_pos (fast_pos k), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((bound (uu (k+1)) (uu k)).trans (by
          rw [mul_assoc, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hi k) L.property)) (fast_pos k).le
    · simpa only [mul_zero] using scale_fast.const_mul ((L : ℝ)*B)

theorem floor_inactive (v : ℕ → Valuation S) {B : ℝ} (hv : ∀ k, ‖v k‖ ≤ B)
    (s : S) (z : ℕ → ℝ)
    (hz : Tendsto (fun k => z k - propensity T β (v k) s) atTop (𝓝 0)) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ k in atTop, a ≤ z k ∧ cutoff k < z k := by
  obtain ⟨a, ha, hp⟩ := exists_pos_le_propensity_on_isCompact T β s
    (isCompact_closedBall (0 : Valuation S) B)
  refine ⟨a/2, half_pos ha, ?_⟩
  filter_upwards [hz.eventually_const_lt (show -(a/2) < 0 by linarith),
    cutoff_zero.eventually_lt_const (half_pos ha)] with k h₁ h₂
  have h₃ := hp (v k) (by simpa [Metric.mem_closedBall] using hv k)
  exact ⟨by linarith, by linarith⟩

theorem relative_error (v : ℕ → Valuation S) {B : ℝ} (hv : ∀ k, ‖v k‖ ≤ B)
    (s : S) (z : ℕ → ℝ)
    (hz : Tendsto (fun k => z k - propensity T β (v k) s) atTop (𝓝 0)) :
    Tendsto (fun k => propensity T β (v k) s / max (z k) (cutoff k) - 1) atTop (𝓝 0) := by
  obtain ⟨a, ha, hp⟩ := floor_inactive T β v hv s z hz
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (g := fun k => ‖z k - propensity T β (v k) s‖ / a) ?_ ?_
  · filter_upwards [hp] with k hk
    have h := ha.trans_le hk.1
    rw [max_eq_left hk.2.le, div_sub_one h.ne', norm_div, norm_sub_rev,
      Real.norm_eq_abs (z k), abs_of_pos h]
    exact div_le_div_of_nonneg_left (norm_nonneg _) ha hk.1
  · simpa using hz.norm.div_const a

end CQL.Probability.IPW
