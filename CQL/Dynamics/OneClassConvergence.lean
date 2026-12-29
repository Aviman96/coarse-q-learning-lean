module

public import CQL.Dynamics.OneClassScalar
public import CQL.Dynamics.ConstantTargetAttraction
public import CQL.Dynamics.FrequencyStability
public import CQL.Dynamics.Stability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One possibly heterogeneous class

Appendix C.5, lines 1763–1784, physical PDF p. 69. Each forward
trajectory approaches one equilibrium, which may depend on that trajectory.
The joint conclusion retains the actual historical frequencies.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}

/-- In the normalized dynamics one constant coordinate relaxes exponentially,
irrespective of all the other assessments. -/
theorem IsNormalizedTrajectoryOn.constant_coord_formula {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) {i : S} {c : ℝ}
    (hc : ∀ w, assessment T β w i = c) {t : ℝ} (ht : 0 ≤ t) :
    v t i - c = Real.exp (-t) * (v 0 i - c) := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivWithinAt (fun j => v j i - c) (0 - (v u i - c)) (Icc 0 t) u := by
    apply (((hasDerivWithinAt_pi.mp (hv u hu.1) i).sub_const c).mono Icc_subset_Ici_self).congr_deriv
    change assessment T β (v u) i - v u i = _
    rw [hc]; ring
  simpa using relaxation_integral_eq (f := fun _ => 0) hd continuousOn_const (t := t) ⟨ht,le_rfl⟩

/-- The retained historical frequency multiplies the valuation error. Its
product evolves by exact unit decay in the joint dynamics. -/
theorem IsJointTrajectoryOn.constant_coord_residual {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Ici 0)) {i : S} {c : ℝ}
    (hc : ∀ w, assessment T β w i = c) {t : ℝ} (ht : 0 ≤ t) :
    (z t).2 i * ((z t).1 i - c) = Real.exp (-t) * ((z 0).2 i * ((z 0).1 i - c)) := by
  let e (u : ℝ) := (z u).2 i * ((z u).1 i - c)
  have hd (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivWithinAt e (0 - e u) (Icc 0 t) u := by
    obtain ⟨hv,hx⟩ := jointTrajectory_deriv_coords hz.2 hu.1 i
    apply ((hx.mul (hv.sub_const c)).mono Icc_subset_Ici_self).congr_deriv
    dsimp [e]
    rw [hc]
    field_simp [((hz.1 hu.1).2.1 i).ne']
    ring
  simpa [e] using relaxation_integral_eq (f := fun _ => 0) hd continuousOn_const (t := t) ⟨ht,le_rfl⟩

theorem IsJointTrajectoryOn.tendsto_constant_coord {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Ici 0)) {i : S} {c : ℝ}
    (hc : ∀ w, assessment T β w i = c) : Tendsto (fun u => (z u).1 i) atTop (𝓝 c) := by
  obtain ⟨ℓ,hℓ,hB⟩ := exists_propensity_floor T β (z 0).1
  let d := min ((z 0).2 i) (ℓ i)
  have hd : 0 < d := lt_min ((hz.1 (show (0:ℝ) ∈ Ici 0 from le_rfl)).2.1 i) (hℓ i)
  let C := |(z 0).2 i * ((z 0).1 i - c)| / d
  have hlim : Tendsto (fun u : ℝ => Real.exp (-u) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const C
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  have hw : IsJointTrajectoryOn T β z (Icc 0 u) :=
    ⟨fun _ h => hz.1 h.1, hz.2.mono Icc_subset_Ici_self⟩
  have hfloor : d ≤ (z u).2 i := (hw.frequency_lower_bounds (t := u) ⟨hu,le_rfl⟩ i
    (fun w h => hB w h i)).2
  have he := congrArg abs (hz.constant_coord_residual hc hu)
  rw [abs_mul, abs_of_pos ((hz.1 hu).2.1 i), abs_mul, abs_of_pos (Real.exp_pos _)] at he
  rw [Real.dist_eq]
  change |(z u).1 i - c| ≤ Real.exp (-u) * (|(z 0).2 i * ((z 0).1 i - c)| / d)
  rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm]
  exact (mul_le_mul_of_nonneg_right hfloor (abs_nonneg _)).trans_eq he

theorem IsNormalizedTrajectoryOn.isSVE_of_tendsto {v : ℝ → Valuation S} {p : Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) (hp : Tendsto v atTop (𝓝 p)) :
    IsSVE T β p := by
  funext s
  have hg : Continuous (fun w : Valuation S => assessment T β w s) :=
    (continuous_apply s).comp ((continuous_assessment_joint T).comp (continuous_id.prodMk continuous_const))
  have hcoord := tendsto_pi_nhds.mp hp s
  exact (sub_eq_zero.mp (zero_of_limited_derivative (u := fun t => v t s)
    (du := fun t => assessment T β (v t) s - v t s)
    (fun t ht => hasDerivWithinAt_pi.mp (hv t ht) s) hcoord
    (((hg.tendsto p).comp hp).sub hcoord))).symm

theorem IsJointTrajectoryOn.isSVE_of_valuation_tendsto {z : ℝ → Valuation S × Valuation S} {p : Valuation S}
    (hz : IsJointTrajectoryOn T β z (Ici 0)) (hp : Tendsto (fun t => (z t).1) atTop (𝓝 p)) :
    IsSVE T β p := by
  have hfull := hz.tendsto_of_valuation_tendsto hp
  funext s
  have hg : Continuous (fun w : Valuation S => assessment T β w s) :=
    (continuous_apply s).comp ((continuous_assessment_joint T).comp (continuous_id.prodMk continuous_const))
  have hprop : Continuous (fun w : Valuation S => propensity T β w s) :=
    (continuous_apply s).comp (contDiff_propensity T β).continuous
  have rate := ((hprop.tendsto p).comp hp).div (tendsto_pi_nhds.mp (continuous_snd.tendsto _ |>.comp hfull) s)
    (propensity_pos T β p s).ne'
  have hcoord := tendsto_pi_nhds.mp hp s
  have hd := rate.mul (((hg.tendsto p).comp hp).sub hcoord)
  rw [div_self (propensity_pos T β p s).ne', one_mul] at hd
  exact (sub_eq_zero.mp (zero_of_limited_derivative
    (fun t ht => (jointTrajectory_deriv_coords hz.2 ht s).1) hcoord hd)).symm

/-- C.5.p1, the normalized trajectories from all finite initial valuations. -/
theorem IsNormalizedTrajectoryOn.tendsto_oneClass {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) (j : S) (c : Valuation S)
    (constant : ∀ i ≠ j, ∀ w, assessment T β w i = c i) :
    ∃ p, IsSVE T β p ∧ Tendsto v atTop (𝓝 p) := by
  have others (i : S) (hi : i ≠ j) : Tendsto (fun t => v t i) atTop (𝓝 (c i)) := by
    apply tendsto_relaxation_of_tendsto (fun _ => c i) _ _ continuousOn_const tendsto_const_nhds
    intro t ht
    simpa only [normalizedDrift, Pi.sub_apply, constant i hi] using hasDerivWithinAt_pi.mp (hv t ht) i
  obtain ⟨p,hp⟩ := tendsto_oneClass_valuation T β v j c others (fun _ => 1) (fun _ _ => one_pos)
    (fun t ht => by simpa only [one_mul, normalizedDrift, Pi.sub_apply] using hasDerivWithinAt_pi.mp (hv t ht) j)
    (fun t ht => (show IsNormalizedTrajectoryOn T β v (Icc 0 t) from hv.mono Icc_subset_Ici_self)
      |>.mapsTo_valuationTrappingBox (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩))
  exact ⟨p, hv.isSVE_of_tendsto hp, hp⟩

/-- C.5.p1, the original joint process on all finite valuations and the
relative interior of the frequency simplex. -/
theorem IsJointTrajectoryOn.tendsto_oneClass {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn T β z (Ici 0)) (j : S) (c : Valuation S)
    (constant : ∀ i ≠ j, ∀ w, assessment T β w i = c i) :
    ∃ p, IsSVE T β p ∧ Tendsto z atTop (𝓝 (p,propensity T β p)) := by
  obtain ⟨p,hp⟩ := tendsto_oneClass_valuation T β (fun t => (z t).1) j c
    (fun i hi => hz.tendsto_constant_coord (constant i hi))
    (fun t => propensity T β (z t).1 j / (z t).2 j)
    (fun t ht => div_pos (propensity_pos T β _ _) ((hz.1 ht).2.1 j))
    (fun t ht => (jointTrajectory_deriv_coords hz.2 ht j).1) (fun t ht => by
      have hw : IsJointTrajectoryOn T β z (Icc 0 t) :=
        ⟨fun _ h => hz.1 h.1, hz.2.mono Icc_subset_Ici_self⟩
      exact hw.mapsTo_valuationTrappingBox ⟨ht,le_rfl⟩)
  exact ⟨p, hz.isSVE_of_valuation_tendsto hp, hz.tendsto_of_valuation_tendsto hp⟩

/-- Each starting point admits a solution. Every solution converges to an SVE,
with the limiting point permitted to depend on the solution. -/
def PointConvergent (T : ReducedTree S) (β : Sensitivity) : Prop :=
  (∀ q : Valuation S, AllForwardFrom (IsNormalizedTrajectoryOn T β) q fun v =>
    ∃ p, IsSVE T β p ∧ Tendsto v atTop (𝓝 p)) ∧
  ∀ q ∈ jointStateDomain S, AllForwardFrom (IsJointTrajectoryOn T β) q fun z =>
    ∃ p, IsSVE T β p ∧ Tendsto z atTop (𝓝 (p,propensity T β p))

theorem pointConvergent_of_trajectories
    (hn : ∀ v, IsNormalizedTrajectoryOn T β v (Ici 0) → ∃ p, IsSVE T β p ∧ Tendsto v atTop (𝓝 p))
    (hj : ∀ z, IsJointTrajectoryOn T β z (Ici 0) →
      ∃ p, IsSVE T β p ∧ Tendsto z atTop (𝓝 (p,propensity T β p))) : PointConvergent T β := by
  constructor
  · intro q
    obtain ⟨v,h0,hv,_⟩ := exists_unique_normalized_forward T β q
    exact ⟨⟨v,h0,hv⟩,fun w _ hw => hn w hw⟩
  · intro q hq
    obtain ⟨z,h0,hz,_⟩ := exists_unique_joint_forward T β q.1 ⟨q.2,hq.2⟩
    exact ⟨⟨z,h0,hz⟩,fun w _ hw => hj w hw⟩

/-- Corollary C.5.p1 for every sensitivity, allowing all targets to be constant. -/
theorem oneClass_pointConvergent (T : ReducedTree S) (β : Sensitivity)
    (h : ∃ j : S, ∀ i ≠ j, ∃ d : ℝ, ∀ w : Valuation S, assessment T β w i = d) :
    PointConvergent T β := by
  obtain ⟨j,h⟩ := h
  let c := assessment T β 0
  have hc (i : S) (hi : i ≠ j) (w : Valuation S) : assessment T β w i = c i := by
    obtain ⟨d,hd⟩ := h i hi
    exact (hd w).trans (hd 0).symm
  exact pointConvergent_of_trajectories (fun _ hv => hv.tendsto_oneClass j c hc)
    (fun _ hz => hz.tendsto_oneClass j c hc)

end CQL
