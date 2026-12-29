module

public import CQL.Dynamics.ConstantTargetFormulas
public import CQL.Dynamics.RelaxationLimit
public import CQL.Dynamics.ForwardExistence
import Mathlib.Tactic.Linarith

/-!
# Global attraction with constant assessments

Proposition A.8, Appendix A, lines 434–455 (physical PDF page 52).
The allowable positive frequency floor can depend on the starting state.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
variable {c : Valuation S} {z : ℝ → Valuation S × Valuation S}

theorem IsJointTrajectoryOn.constantTarget_coord_bound (hz : IsJointTrajectoryOn T β z (Ici 0))
    (hc : ∀ v, assessment T β v = c) {t d : ℝ} (ht : 0 ≤ t) (s : S) (hd : 0 < d)
    (hfloor : d ≤ (z t).2 s) :
    dist ((z t).1 s) (c s) ≤ (1/d) * dist (z 0).1 c * Real.exp (-t) := by
  have hw : IsJointTrajectoryOn T β z (Icc 0 t) :=
    ⟨fun _ hu => hz.1 hu.1,hz.2.mono Icc_subset_Ici_self⟩
  have hzero := (hz.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)).2
  have hone : (z 0).2 s ≤ 1 :=
    (Finset.single_le_sum (fun i _ => (hzero.1 i).le) (Finset.mem_univ s)).trans_eq hzero.2
  have hratio : (z 0).2 s / (z t).2 s ≤ 1/d := by
    calc
      _ ≤ 1 / (z t).2 s := div_le_div_of_nonneg_right hone (hd.le.trans hfloor)
      _ ≤ 1 / d := one_div_le_one_div_of_le hd hfloor
  rw [Real.dist_eq,hw.constantTarget_formula hc (t := t) ⟨ht,le_rfl⟩ s, sub_zero, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _),abs_of_nonneg (div_nonneg (hzero.1 s).le (hd.le.trans hfloor))]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hratio (dist_le_pi_dist (z 0).1 c s) (abs_nonneg _) (one_div_nonneg.mpr hd.le)) (Real.exp_pos _).le

theorem IsNormalizedTrajectoryOn.tendsto_constantTarget {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) (hc : ∀ v, assessment T β v = c) :
    Tendsto v atTop (𝓝 c) := by
  have he := tendsto_const_nhds (x := c) |>.add
    (Real.tendsto_exp_neg_atTop_nhds_zero.smul (tendsto_const_nhds (x := v 0 - c)))
  refine (show Tendsto (fun t : ℝ => c + Real.exp (-t) • (v 0-c)) atTop (𝓝 c) by simpa using he).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [sub_zero] using ((show IsNormalizedTrajectoryOn T β v (Icc 0 t) from hv.mono Icc_subset_Ici_self)
    |>.constantTarget_formula hc (t := t) ⟨ht,le_rfl⟩).symm

theorem IsJointTrajectoryOn.tendsto_constantTarget (hz : IsJointTrajectoryOn T β z (Ici 0))
    (hc : ∀ v, assessment T β v = c) : Tendsto z atTop (𝓝 (c,propensity T β c)) := by
  obtain ⟨ℓ,hℓ,hB⟩ := exists_propensity_floor T β (z 0).1
  have hv : Tendsto (fun t => (z t).1) atTop (𝓝 c) := by
    apply tendsto_pi_nhds.mpr
    intro s
    let d := min ((z 0).2 s) (ℓ s)
    have hd : 0 < d := lt_min ((hz.1 (show (0 : ℝ) ∈ Ici 0 from le_rfl)).2.1 s) (hℓ s)
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (show Tendsto (fun t : ℝ => ((1/d)*dist (z 0).1 c) * Real.exp (-t)) atTop (𝓝 0) by
        simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul ((1/d)*dist (z 0).1 c))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hw : IsJointTrajectoryOn T β z (Icc 0 t) :=
      ⟨fun _ hu => hz.1 hu.1,hz.2.mono Icc_subset_Ici_self⟩
    exact hz.constantTarget_coord_bound hc ht s hd
      (hw.frequency_lower_bounds (t := t) ⟨ht,le_rfl⟩ s (fun u hu => hB u hu s)).2
  refine hv.prodMk_nhds (tendsto_pi_nhds.mpr fun s => ?_)
  have hp : Continuous (fun v => propensity T β v s) := (contDiff_pi.mp (contDiff_propensity T β) s).continuous
  exact tendsto_relaxation_of_tendsto _ _ _ (hp.comp_continuousOn
    (continuous_fst.comp_continuousOn hz.2.continuousOn)) ((hp.tendsto c).comp hv)
    (fun _ ht => (jointTrajectory_deriv_coords hz.2 ht s).2)

end CQL
