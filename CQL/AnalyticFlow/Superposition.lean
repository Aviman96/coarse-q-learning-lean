module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Superposition near constant maps

Power series of a real analytic function lift to continuous maps on a compact
space with the sup norm. Each lifted coefficient is defined pointwise. Its
operator norm is no larger, so the original convergence radius suffices.
-/

@[expose] public section
noncomputable section

namespace CQL.AnalyticFlow

open Set Filter
open scoped ENNReal Topology NNReal

variable {X E G : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Postcomposition, extended by zero when the composite is discontinuous. -/
def postcomp (f : E → G) (u : C(X, E)) : C(X, G) := by
  classical
  exact if h : Continuous (f ∘ u) then ⟨f ∘ u, h⟩ else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
theorem postcomp_apply {f : E → G} {u : C(X, E)} (h : Continuous (f ∘ u)) (a : X) :
    postcomp f u a = f (u a) := by
  rw [postcomp, dite_eq_left h]
  rfl

variable {n : ℕ}

private def liftCoeff (p : E [×n]→L[ℝ] G) : (Fin n → C(X, E)) →ₘₗ[ℝ] C(X, G) where
  toFun u := ⟨fun a => p (fun i => u i a),
    p.cont.comp (continuous_pi fun i => (u i).continuous)⟩
  map_update_add' u i v w := by
    apply ContinuousMap.ext
    intro a
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ a)).map_update_add u i v w
  map_update_smul' u i c v := by
    apply ContinuousMap.ext
    intro a
    exact (p.compContinuousLinearMap (fun _ => ContinuousMap.evalCLM ℝ a)).map_update_smul u i c v

variable [CompactSpace X]

private theorem liftCoeff_bound (p : E [×n]→L[ℝ] G) (u : Fin n → C(X, E)) :
    ‖liftCoeff p u‖ ≤ ‖p‖ * ∏ i, ‖u i‖ := by
  apply (ContinuousMap.norm_le _ (C := ‖p‖ * ∏ i, ‖u i‖) (by positivity)).mpr
  intro a
  exact (p.le_opNorm (fun i => u i a)).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (u i).norm_coe_le_norm a)) (norm_nonneg _))

private def liftSeries (p : FormalMultilinearSeries ℝ E G) :
    FormalMultilinearSeries ℝ C(X, E) C(X, G) :=
  fun n => (liftCoeff (X := X) (p n)).mkContinuous ‖p n‖ (liftCoeff_bound (X := X) (p n))

/-- Real analyticity on the function space at a constant argument. No
continuity assumption is needed away from a neighborhood of the value. -/
theorem analyticAt_postcomp_const [CompleteSpace G] (X : Type*) [TopologicalSpace X]
    [CompactSpace X] {f : E → G} {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (postcomp f) (ContinuousMap.const X x) := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries ℝ C(X, E) C(X, G) := liftSeries p
  have hr : r ≤ q.radius := by
    refine hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le (p := q) ?_)
    intro n
    exact MultilinearMap.mkContinuous_norm_le (liftCoeff (X := X) (p n))
      (norm_nonneg (p n)) (liftCoeff_bound (X := X) (p n))
  refine ⟨q, r, hr, hp.r_pos, ?_⟩
  intro v hv
  have hv' (a : X) : v a ∈ Metric.eball (0 : E) r := by
    rw [Metric.mem_eball, edist_zero_right] at hv ⊢
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (show ‖v a‖₊ ≤ ‖v‖₊ from
      v.norm_coe_le_norm a)) hv
  have hc : Continuous (f ∘ (ContinuousMap.const X x + v : C(X, E))) := by
    apply hp.continuousOn.comp_continuous (ContinuousMap.continuous _)
    intro a
    change x + v a ∈ Metric.eball x r
    simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hv' a
  have hvq : v ∈ Metric.eball (0 : C(X, E)) q.radius := lt_of_lt_of_le hv hr
  obtain ⟨y, hy⟩ := q.summable hvq
  have he : y = postcomp f (ContinuousMap.const X x + v) := by
    apply ContinuousMap.ext
    intro a
    rw [postcomp_apply hc]
    have hs : HasSum (fun n => p n (fun _ => v a)) (y a) :=
      hy.map (ContinuousMap.evalCLM ℝ a) (ContinuousMap.evalCLM ℝ a).continuous
    exact hs.unique (hp.hasSum (hv' a))
  exact he ▸ hy

end CQL.AnalyticFlow
