module

public import CQL.Dynamics.PayoffClipping
public import CQL.Dynamics.JointRateBounds
public import CQL.Dynamics.ForwardExistence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Attraction and positive invariance of the payoff box

Remark D.3, Appendix D, lines 1964–1970, physical PDF p. 71.
Both original flows satisfy these conclusions for every tree and sensitivity.
For a constant target in a single coordinate, an initial value above that
target remains strictly above it at every finite time.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}

private theorem distance_decay {v : ℝ → Valuation S} {a : ℝ} (ha : 0 < a)
    (h : ∀ t ≥ 0, Metric.infDist (v t) (payoffBox T) ≤ Real.exp (-(a*t))*Metric.infDist (v 0) (payoffBox T)) :
    Tendsto (fun t => Metric.infDist (v t) (payoffBox T)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => a*t) atTop atTop := tendsto_id.const_mul_atTop ha
  apply squeeze_zero' (Eventually.of_forall fun _ => Metric.infDist_nonneg) (eventually_atTop.mpr ⟨0,h⟩)
  simpa only [zero_mul,Function.comp_def] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).mul_const (Metric.infDist (v 0) (payoffBox T))

private theorem box_mem_of_trapping {p v : Valuation S} (hp : p ∈ payoffBox T)
    (hv : v ∈ valuationTrappingBox T p) : v ∈ payoffBox T :=
  ⟨fun i => by simpa only [min_eq_right (hp.1 i)] using hv.1 i,
   fun i => by simpa only [max_eq_right (hp.2 i)] using hv.2 i⟩

theorem IsNormalizedTrajectoryOn.payoffBox_attraction_invariance {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    Tendsto (fun t => Metric.infDist (v t) (payoffBox T)) atTop (𝓝 0) ∧
      (v 0 ∈ payoffBox T → MapsTo v (Ici 0) (payoffBox T)) := by
  constructor
  · apply distance_decay (a := 1) one_pos
    intro t ht
    exact infDist_payoffBox_le_exp (T := T) (β := β) (v := v) (rate := fun _ _ => 1) one_pos
      (fun j hj s => by rw [one_mul]; exact hasDerivWithinAt_pi.mp (hv j hj) s) (fun _ _ _ => le_rfl) ht
  · intro h0 t ht
    have hw : IsNormalizedTrajectoryOn T β v (Icc 0 t) := hv.mono Icc_subset_Ici_self
    exact box_mem_of_trapping h0 (hw.mapsTo_valuationTrappingBox (x := t) ⟨ht,le_rfl⟩)

theorem IsJointTrajectoryOn.payoffBox_attraction_invariance {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    Tendsto (fun t => Metric.infDist (z t).1 (payoffBox T)) atTop (𝓝 0) ∧
      ((z 0).1 ∈ payoffBox T → MapsTo (fun t => (z t).1) (Ici 0) (payoffBox T)) := by
  constructor
  · obtain ⟨ρ,hρ,a,ha,_,_,hr⟩ := exists_jointRate_bounds_near T β (z 0) (hz.1 (show 0 ∈ Ici (0 : ℝ) from le_rfl))
    have hrate := hr z hz (by simpa only [dist_self] using hρ)
    apply distance_decay (v := fun t => (z t).1) ha
    exact fun _ ht => infDist_payoffBox_le_exp ha (fun _ hj s => (jointTrajectory_deriv_coords hz.2 hj s).1)
      (fun j hj s => (hrate j hj s).1) ht
  · intro h0 t ht
    have hw : IsJointTrajectoryOn T β z (Icc 0 t) := ⟨fun _ hu => hz.1 hu.1,hz.2.mono Icc_subset_Ici_self⟩
    exact box_mem_of_trapping h0 (hw.mapsTo_valuationTrappingBox (x := t) ⟨ht,le_rfl⟩)

theorem IsNormalizedTrajectoryOn.above_constantCoordinate {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) {i : S} {c : ℝ} (hc : ∀ q, assessment T β q i = c)
    (h0 : c < v 0 i) {t : ℝ} (ht : 0 ≤ t) : c < v t i := by
  have hw : IsNormalizedTrajectoryOn T β v (Icc 0 t) := hv.mono Icc_subset_Ici_self
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt (fun j => v j i-c)
      (0-(v s i-c)) (Icc 0 t) s := by
    apply ((hasDerivWithinAt_pi.mp (hw s hs) i).sub_const c).congr_deriv
    change assessment T β (v s) i - v s i = _
    rw [hc]; ring
  have he := relaxation_integral_eq (x := fun s => v s i-c) (f := fun _ => 0) hd continuousOn_const
    (t := t) ⟨ht,le_rfl⟩
  simp only [sub_zero,mul_zero,intervalIntegral.integral_zero,add_zero] at he
  exact sub_pos.mp (he ▸ mul_pos (Real.exp_pos _) (sub_pos.mpr h0))

theorem IsJointTrajectoryOn.above_constantCoordinate {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Ici 0)) {i : S} {c : ℝ} (hc : ∀ q, assessment T β q i = c)
    (h0 : c < (z 0).1 i) {t : ℝ} (ht : 0 ≤ t) : c < (z t).1 i := by
  let Y (s : ℝ) := ((z s).1 i-c)*(z s).2 i
  have hw : IsJointTrajectoryOn T β z (Icc 0 t) := ⟨fun _ hu => hz.1 hu.1,hz.2.mono Icc_subset_Ici_self⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt Y (0-Y s) (Icc 0 t) s := by
    obtain ⟨dv,dx⟩ := jointTrajectory_deriv_coords hw.2 hs i
    apply ((dv.sub_const c).mul dx).congr_deriv
    dsimp [Y]
    rw [hc]
    field_simp [((hw.1 hs).2.1 i).ne']
    ring
  have he := relaxation_integral_eq (x := Y) (f := fun _ => 0) hd continuousOn_const (t := t) ⟨ht,le_rfl⟩
  simp only [sub_zero,mul_zero,intervalIntegral.integral_zero,add_zero] at he
  have hpos : 0 < Y t := he ▸ mul_pos (Real.exp_pos _)
    (mul_pos (sub_pos.mpr h0) ((hz.1 (show 0 ∈ Ici (0 : ℝ) from le_rfl)).2.1 i))
  exact sub_pos.mp (pos_of_mul_pos_left hpos ((hz.1 ht).2.1 i).le)

private theorem outside_upper_consequences {v : ℝ → Valuation S} {i : S}
    (h : ∀ t ≥ 0, payoffMax T i < v t i)
    (hlim : Tendsto (fun t => Metric.infDist (v t) (payoffBox T)) atTop (𝓝 0)) :
    (∀ t ≥ 0, v t ∉ payoffBox T) ∧ Tendsto (fun t => v t i) atTop (𝓝 (payoffMax T i)) := by
  refine ⟨fun t ht hk => (not_lt_of_ge (show v t i ≤ payoffMax T i from hk.2 i)) (h t ht),?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hbox := (payoffClip_mem T (v t)).2 i
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (h t ht).le),infDist_payoffBox_eq_norm]
  calc
    _ ≤ v t i-payoffClip T (v t) i := sub_le_sub_left hbox _
    _ ≤ |v t i-payoffClip T (v t) i| := le_abs_self _
    _ ≤ _ := norm_le_pi_norm (v t-payoffClip T (v t)) i

/-- A constant target at the upper endpoint is approached from above by the normalized
coordinate. The path stays outside the payoff box at every finite forward time. -/
theorem IsNormalizedTrajectoryOn.outside_of_constantUpper {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) {i : S}
    (hc : ∀ q, assessment T β q i = payoffMax T i) (h0 : payoffMax T i < v 0 i) :
    (∀ t ≥ 0, v t ∉ payoffBox T) ∧ Tendsto (fun t => v t i) atTop (𝓝 (payoffMax T i)) :=
  outside_upper_consequences (fun _ ht => hv.above_constantCoordinate hc h0 ht) hv.payoffBox_attraction_invariance.1

/-- The same finite-time nonentry conclusion for the actual joint system. -/
theorem IsJointTrajectoryOn.outside_of_constantUpper {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Ici 0)) {i : S}
    (hc : ∀ q, assessment T β q i = payoffMax T i) (h0 : payoffMax T i < (z 0).1 i) :
    (∀ t ≥ 0, (z t).1 ∉ payoffBox T) ∧ Tendsto (fun t => (z t).1 i) atTop (𝓝 (payoffMax T i)) :=
  outside_upper_consequences (v := fun t => (z t).1)
    (fun _ ht => hz.above_constantCoordinate hc h0 ht) hz.payoffBox_attraction_invariance.1

end CQL
