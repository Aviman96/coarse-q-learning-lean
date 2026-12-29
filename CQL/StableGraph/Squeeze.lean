module

public import CQL.StableGraph.Inverse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Choosing one backward step from a quadratic repeller

The physical projection need not stay in the unit square along every
negative-time path. Only existence of a finite segment and the energy
at its terminal point enter the backward estimate.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust.Θ

open Set Filter AnalyticFlow StableGraph
open scoped Topology

variable (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
  {z : JointChart} {y : Joint} {p : ℝ × ℝ} {t : ℝ}

theorem contraction_time (hv : IsSVE θ.tree β V)
    (R : PlanarSource.Repeller (θ.field β) (shares β V)) :
    ∃ T > (0:ℝ), StepAt (backward θ.chartOpen (θ.skewField β) T) (shares β V) := by
  let p := shares β V
  have hl : Tendsto (fun T => Real.exp (R.P.rate * T) * R.P.d) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop R.P.rate_pos)).atTop_mul_const
      R.P.det_pos
  obtain ⟨T,ht,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hl.eventually (eventually_ge_atTop (8 * R.P.size)))).exists
  have h := θ.skew_at hv
  refine ⟨T,ht,h.step T ?_⟩
  have hr := stationary h.center h.fixed (-T)
  have hc : ContinuousAt (fun q : ℝ × ℝ => (q,(0:Valuation Classes))) p :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [R.neighborhood, hc.eventually (h.near_segment hr).2] with q hq hd
  let u := (flow θ.chartOpen (θ.skewField β) ((q,0),-T)).1 - p
  have he := θ.plane_decrease R ht.le hq hd.mem_domain
  have hm : 8 * R.P.size * ‖u‖^2 ≤ 2 * R.P.size * ‖q-p‖^2 := by
    refine (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖u‖)).trans ?_
    rw [mul_assoc]
    exact he
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
  change ‖u‖^2 ≤ (1/2 * ‖q-p‖)^2
  apply le_of_mul_le_mul_left _ R.P.size_pos
  linarith only [hm]

end CQL.Cycling.Robust.Θ
