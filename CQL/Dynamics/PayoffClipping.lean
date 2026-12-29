module

public import CQL.Core.Assessment
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clipping valuations to the payoff box

Theorem D.2, Appendix lines 1891–1917, physical PDF page 71.
Coordinate comparison gives the exponential estimate (D.5) even for starts
outside the box, with a different adjustment rate in every coordinate.
-/

@[expose] public section

noncomputable section

open Set

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The nearest-point coordinate projection onto the closed incidence-payoff box. -/
def payoffClip (T : ReducedTree S) (v : Valuation S) : Valuation S :=
  fun s => max (payoffMin T s) (min (payoffMax T s) (v s))

theorem payoffClip_mem (T : ReducedTree S) (v : Valuation S) : payoffClip T v ∈ payoffBox T :=
  ⟨fun _ => le_max_left _ _, fun s => max_le (payoffMin_le_max T s) (min_le_left _ _)⟩

private theorem clip_coordinate_distances {l u x p : ℝ} (hl : l ≤ p) (hu : p ≤ u) :
    |max l (min u x) - p| ≤ |x - p| ∧ |x - max l (min u x)| ≤ |x - p| := by
  grind [abs]

variable {T : ReducedTree S} {β : Sensitivity} {v p : Valuation S}

theorem norm_payoffClip_sub_le (hp : p ∈ payoffBox T) : ‖payoffClip T v - p‖ ≤ ‖v - p‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s => ?_
  exact (clip_coordinate_distances (x := v s) (hp.1 s) (hp.2 s)).1.trans (norm_le_pi_norm (v-p) s)

theorem norm_sub_payoffClip_le (hp : p ∈ payoffBox T) : ‖v - payoffClip T v‖ ≤ ‖v - p‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s => ?_
  exact (clip_coordinate_distances (x := v s) (hp.1 s) (hp.2 s)).2.trans (norm_le_pi_norm (v-p) s)

/-- The supremum-norm residual realizes the metric distance to the entire box. -/
theorem infDist_payoffBox_eq_norm (T : ReducedTree S) (v : Valuation S) :
    Metric.infDist v (payoffBox T) = ‖v - payoffClip T v‖ := by
  refine le_antisymm (Metric.infDist_le_dist_of_mem (payoffClip_mem T v)) ?_
  exact (Metric.le_infDist ⟨_, payoffClip_mem T v⟩).2 fun _ hp => norm_sub_payoffClip_le hp

/-- Scalar upper comparison with a moving exponential barrier. At contact with
the barrier raised by ε the scalar derivative is strictly smaller. -/
private theorem relaxation_le_exp_barrier {u target rate : ℝ → ℝ} {a U D t : ℝ}
    (ha : 0 < a) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hu : ∀ j ∈ Icc 0 t, HasDerivWithinAt u (rate j * (target j - u j)) (Icc 0 t) j)
    (hr : ∀ j ∈ Icc 0 t, a ≤ rate j) (hU : ∀ j ∈ Icc 0 t, target j ≤ U)
    (hzero : u 0 ≤ U + D) : u t ≤ U + Real.exp (-(a*t)) * D := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let B (j : ℝ) := U + Real.exp (-(a*j)) * D + ε
  have hB (j : ℝ) : HasDerivAt B (-(a * (Real.exp (-(a*j)) * D))) j := by
    have h := (((((hasDerivAt_id j).const_mul a).neg.exp).mul_const D).const_add U).add_const ε
    exact h.congr_deriv (by change Real.exp (-(a*j)) * -(a*1) * D = _; ring)
  apply image_le_of_deriv_right_lt_deriv_boundary (HasDerivWithinAt.continuousOn hu)
    (fun j hj => (hu j (Ico_subset_Icc_self hj)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hj))
    (B := B) (show u 0 ≤ B 0 by simp [B]; linarith) hB _ ⟨ht, le_rfl⟩
  intro j hj hcontact
  let E := Real.exp (-(a*j)) * D
  have hE : 0 ≤ E := mul_nonneg (Real.exp_pos _).le hD
  have hrj := hr j (Ico_subset_Icc_self hj)
  have htr := hU j (Ico_subset_Icc_self hj)
  change u j = U + E + ε at hcontact
  calc
    rate j * (target j - u j) ≤ rate j * (-(E + ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) (ha.le.trans hrj)
    _ ≤ a * (-(E + ε)) := mul_le_mul_of_nonpos_right hrj (by linarith)
    _ < -(a * E) := by nlinarith only [mul_pos ha hε]

/-- A constant scalar coordinate relaxes exponentially even if its positive
adjustment rate varies with time and with the historical state. -/
theorem constant_coord_error_le_exp {v rate : ℝ → ℝ} {a c D t : ℝ}
    (ha : 0 < a) (hD : 0 ≤ D) (ht : 0 ≤ t) (h0 : |v 0-c| ≤ D)
    (hd : ∀ u ∈ Icc 0 t, HasDerivWithinAt v (rate u*(c-v u)) (Icc 0 t) u)
    (hr : ∀ u ∈ Icc 0 t, a ≤ rate u) : |v t-c| ≤ Real.exp (-(a*t))*D := by
  have upper := relaxation_le_exp_barrier (U := c) ha hD ht hd hr (fun _ _ => le_rfl)
    (by linarith [(abs_le.mp h0).2])
  have lower := relaxation_le_exp_barrier (u := fun s => -v s) (target := fun _ => -c)
    (U := -c) ha hD ht (fun s hs => (hd s hs).neg.congr_deriv (by ring)) hr
    (fun _ _ => le_rfl) (by linarith [(abs_le.mp h0).1])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Equation (D.5), with the actual derivative of each coordinate and no
restriction on initial valuations or on rates beyond their common lower bound. -/
theorem norm_sub_payoffClip_le_exp {v rate : ℝ → Valuation S} {a : ℝ}
    (ha : 0 < a)
    (hv : ∀ t ≥ 0, ∀ s, HasDerivWithinAt (fun u => v u s)
      (rate t s * (assessment T β (v t) s - v t s)) (Ici 0) t)
    (hr : ∀ t ≥ 0, ∀ s, a ≤ rate t s) {t : ℝ} (ht : 0 ≤ t) :
    ‖v t - payoffClip T (v t)‖ ≤ Real.exp (-(a*t)) * ‖v 0 - payoffClip T (v 0)‖ := by
  let D := ‖v 0 - payoffClip T (v 0)‖
  let E := Real.exp (-(a*t)) * D
  have hE : 0 ≤ E := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hE).2 fun s => ?_
  have hinit : |v 0 s - payoffClip T (v 0) s| ≤ D :=
    norm_le_pi_norm (v 0 - payoffClip T (v 0)) s
  obtain ⟨hinitL, hinitU⟩ := abs_le.mp hinit
  have hclip := payoffClip_mem T (v 0)
  have hd (j : ℝ) (hj : j ∈ Icc 0 t) :=
    (hv j hj.1 s).mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
  have upper : v t s ≤ payoffMax T s + E :=
    relaxation_le_exp_barrier ha (norm_nonneg _) ht hd (fun j hj => hr j hj.1 s)
      (fun j _ => (assessment_mem_payoffBox T β (v j)).2 s) (by linarith [hclip.2 s])
  have lower : -v t s ≤ -payoffMin T s + E := by
    apply relaxation_le_exp_barrier (u := fun j => -v j s)
      (target := fun j => -assessment T β (v j) s) (rate := fun j => rate j s)
      ha (norm_nonneg _) ht _ (fun j hj => hr j hj.1 s)
      (fun j _ => neg_le_neg ((assessment_mem_payoffBox T β (v j)).1 s)) (by linarith [hclip.1 s])
    intro j hj
    exact (hd j hj).neg.congr_deriv (by ring)
  change |v t s - max (payoffMin T s) (min (payoffMax T s) (v t s))| ≤ E
  have hLU := payoffMin_le_max T s
  grind [abs]

/-- The metric-distance formulation of (D.5) in the ambient finite-product sup norm. -/
theorem infDist_payoffBox_le_exp {v rate : ℝ → Valuation S} {a : ℝ}
    (ha : 0 < a)
    (hv : ∀ t ≥ 0, ∀ s, HasDerivWithinAt (fun u => v u s)
      (rate t s * (assessment T β (v t) s - v t s)) (Ici 0) t)
    (hr : ∀ t ≥ 0, ∀ s, a ≤ rate t s) {t : ℝ} (ht : 0 ≤ t) :
    Metric.infDist (v t) (payoffBox T) ≤ Real.exp (-(a*t)) * Metric.infDist (v 0) (payoffBox T) := by
  simpa only [infDist_payoffBox_eq_norm] using norm_sub_payoffClip_le_exp ha hv hr ht

end CQL
