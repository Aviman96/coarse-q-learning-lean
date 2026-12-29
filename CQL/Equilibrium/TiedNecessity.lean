module

public import CQL.Equilibrium.TiedDecay
public import CQL.Equilibrium.TiedEstimates
import all CQL.Equilibrium.ClosestPersistence
import Mathlib.Tactic.Linarith

/-!
# Necessity of the full closest-loss average

December B.6, lines 3443–3455. Although the change of coordinates
grows with β, every winner on a fixed-point sequence converges
exponentially. This controls the rescaled distance as well as the
original distance, even if a losing class has several closest winners.
-/

@[expose] public section
noncomputable section
open Filter Metric Set
open scoped NNReal Topology
namespace CQL.TiedBounds
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {u : Valuation S} {a : Selector T.support} {r η C : ℝ}

variable (h : TiedBounds T u a r η C)

theorem scaled_distance {β : Sensitivity} (hβ : 1 ≤ β)
    {v : Valuation S} (hv : v ∈ closedBall u r) (he : IsSVE T β v) :
    dist ((h.diagonal β).scale v) ((h.diagonal β).scale u) ≤
      dist v u + (h.diagonal β).bound * (C * Real.exp (-((β : ℝ)*η))) := by
  let d := h.diagonal β
  have hn := mul_nonneg d.bound_pos.le (mul_nonneg h.const_pos.le
    (Real.exp_pos (-((β : ℝ)*η))).le)
  rw [dist_eq_norm, ← map_sub]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg dist_nonneg hn)).mpr fun i => ?_
  rw [PositiveDiagonal.scale_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (d.pos i)]
  by_cases hi : i ∈ WinningClasses a
  · rw [h.winner β hi]
    have estimate : |(v-u) i| ≤ C * Real.exp (-((β : ℝ)*η)) := by
      rw [Pi.sub_apply, congrFun (show v = assessment T β v from he) i]
      exact h.pin β hβ v hv i hi
    exact (mul_le_mul_of_nonneg_left estimate d.bound_pos.le).trans (le_add_of_nonneg_left dist_nonneg)
  · rw [h.loser β hi, one_mul, dist_eq_norm]
    exact (norm_le_pi_norm (v-u) i).trans (le_add_of_nonneg_right hn)

include h in
theorem necessity (hs : IsLSVE T u) : IsClosestConsistent T u := by
  obtain ⟨b,z,hb,hfix,hz⟩ := hs
  have hu : Tendsto (fun n => dist (z n) u) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hz
  have small := (sensitivity_exp_neg (half_pos h.rate_pos) 1).comp hb
  have center := (sensitivity_exp_neg h.rate_pos C).comp hb
  have total := (hu.add small).add center
  rw [add_zero, add_zero] at total
  have close : Tendsto z atTop (𝓝 (closestAssessment T u)) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ total)
    filter_upwards [hb.eventually h.eventual, hz.eventually (closedBall_mem_nhds u h.radius_pos)]
      with n hβ hv
    obtain ⟨h₁, _, he, hl⟩ := hβ
    let d := h.diagonal (b n)
    have h₀ : u ∈ closedBall u r := mem_closedBall_self h.radius_pos.le
    have H := d.conjugate_distance hl hv h₀
    rw [← (show z n = assessment T (b n) (z n) from hfix n)] at H
    have hle : dist (z n) (assessment T (b n) u) ≤ dist (z n) u +
        Real.exp (-((b n : ℝ)*(η/2))) := by
      refine (d.dist_scale _ _).trans (H.trans ?_)
      exact (mul_le_of_le_one_left dist_nonneg (by norm_num : ((1/2 : ℝ≥0) : ℝ) ≤ 1)).trans
        ((h.scaled_distance h₁ hv (hfix n)).trans (add_le_add_right he _))
    apply (dist_triangle (z n) (assessment T (b n) u) (closestAssessment T u)).trans
    simp only [Function.comp_apply, one_mul]
    exact add_le_add hle ((dist_eq_norm _ _).trans_le (h.center (b n) h₁))
  exact fun s => congrFun (tendsto_nhds_unique hz close) s

end CQL.TiedBounds
