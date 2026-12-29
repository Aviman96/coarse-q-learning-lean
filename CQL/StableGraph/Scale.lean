module

public import CQL.AnalyticFlow.PathEquation
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.NormNum

/-!
# Rescaling a tail by the normal coordinate

At one backward step the future tangential state is evaluated at the
smaller scale a·s. The normal coordinate at the present scale is s·d.
The operator on the product of the parameter and the whole path has
norm at most one. All paths are continuous at scale zero.
-/

@[expose] public section
noncomputable section
namespace CQL.StableGraph

open Set Filter AnalyticFlow
open scoped unitInterval Topology

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

def scales (a : I) : N × C(I, E) →L[ℝ] C(I, E × N) := by
  let L : N × C(I, E) →ₗ[ℝ] C(I, E × N) :=
    { toFun := fun p => ⟨fun s => (p.2 (a*s), (s:ℝ) • p.1),
        (p.2.continuous.comp (continuous_const.mul continuous_id)).prodMk
          (continuous_subtype_val.smul continuous_const)⟩
      map_add' := by
        intro p q
        ext s <;> simp [smul_add]
      map_smul' := by
        intro c p
        ext s <;> simp [smul_comm (s:ℝ) c] }
  refine L.mkContinuous 1 (fun p => ?_)
  rw [one_mul]
  refine ((L p).norm_le (norm_nonneg p)).mpr (fun s => ?_)
  change ‖(p.2 (a*s), (s:ℝ) • p.1)‖ ≤ ‖p‖
  rw [Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
  exact max_le ((p.2.norm_coe_le_norm _).trans (le_max_right _ _))
    ((mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans (le_max_left _ _))

theorem scales_const (a : I) (x : E) :
    scales a ((0:N), ContinuousMap.const I x) = ContinuousMap.const I (x,0) := by
  ext s
  · rfl
  · exact smul_zero (s:ℝ)

variable {B : E × N → E} {x : E}

def step (a : I) (B : E × N → E) (p : N × C(I, E)) := postcomp B (scales a p)

theorem step_analytic [CompleteSpace E] (a : I) (h : AnalyticAt ℝ B (x,0)) :
    AnalyticAt ℝ (step a B) (0, ContinuousMap.const I x) :=
  (analyticAt_postcomp_const I h).comp_of_eq ((scales (N := N) (E := E) a).analyticAt _)
    (scales_const a x)

theorem near_scales {P : E × N → Prop} (a : I) (h : ∀ᶠ y in 𝓝 (x,(0:N)), P y) :
    ∀ᶠ p in 𝓝 ((0:N), ContinuousMap.const I x), ∀ s : I, P (scales a p s) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h
  have hc : Tendsto (scales a) (𝓝 ((0:N), ContinuousMap.const I x))
      (𝓝 (ContinuousMap.const I (x,(0:N)))) :=
    by rw [← scales_const (N := N) a x]; exact (scales a).continuous.continuousAt.tendsto
  filter_upwards [hc (Metric.ball_mem_nhds _ hr)] with p hp s
  exact hb ((ContinuousMap.dist_apply_le_dist s).trans_lt (Metric.mem_ball.mp hp))

theorem near_step [CompleteSpace E] (a : I) (h : AnalyticAt ℝ B (x,0)) :
    ∀ᶠ p in 𝓝 ((0:N), ContinuousMap.const I x), ∀ s : I,
      step a B p s = B (p.2 (a*s), (s:ℝ) • p.1) := by
  filter_upwards [near_scales a h.eventually_analyticAt] with p hp s
  exact postcomp_apply (continuous_iff_continuousAt.mpr fun t =>
    (hp t).continuousAt.comp (scales a p).continuous.continuousAt) s

theorem step_const (a : I) (hx : B (x,0) = x) :
    step a B (0, ContinuousMap.const I x) = ContinuousMap.const I x := by
  unfold step
  rw [scales_const]
  exact ContinuousMap.ext fun s => (postcomp_apply (show Continuous (B ∘ (ContinuousMap.const I (x,(0:N)))) from
    (show Continuous (fun _ : I => B (x,0)) from continuous_const)) s).trans hx

end CQL.StableGraph
