module

public import CQL.Dynamics.ConstantTargetStability
import Mathlib.Tactic.Linarith

/-!
# Transfer of convergence and stability to the observed frequencies

Theorem D.2, Appendix D, lines 1942–1958 (physical PDF p. 71).
The frequency equation is a scalar relaxation of the current propensity.
Continuity of propensity transfers a common Lyapunov neighborhood in valuation
coordinates to a common neighborhood for the joint state.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {β : Sensitivity}
variable {p : Valuation S} {z : ℝ → Valuation S × Valuation S}

theorem IsJointTrajectoryOn.tendsto_of_valuation_tendsto (hz : IsJointTrajectoryOn T β z (Ici 0))
    (hp : Tendsto (fun t => (z t).1) atTop (𝓝 p)) :
    Tendsto z atTop (𝓝 (p,propensity T β p)) := by
  refine hp.prodMk_nhds (tendsto_pi_nhds.mpr fun s => ?_)
  have hc : Continuous (fun v => propensity T β v s) := (contDiff_pi.mp (contDiff_propensity T β) s).continuous
  exact tendsto_relaxation_of_tendsto _ _ _ (hc.comp_continuousOn
    (continuous_fst.comp_continuousOn hz.2.continuousOn)) ((hc.tendsto p).comp hp)
    (fun _ ht => (jointTrajectory_deriv_coords hz.2 ht s).2)

/-- A valuation estimate uniform over nearby joint initial states controls both components. -/
theorem joint_lyapunovStable_of_valuation_bound
    (h : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q ∈ jointStateDomain S, dist q (p,propensity T β p) < δ →
      ∀ z, z 0 = q → IsJointTrajectoryOn T β z (Ici 0) → ∀ t ≥ (0 : ℝ), dist (z t).1 p < ε) :
    LyapunovStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p) := by
  intro ε hε
  obtain ⟨η,hη,hprop⟩ := Metric.continuousAt_iff.mp ((contDiff_propensity T β).continuous.continuousAt (x := p))
    (ε/2) (half_pos hε)
  obtain ⟨δ,hδ,hcontrol⟩ := h (min η (ε/2)) (lt_min hη (half_pos hε))
  refine ⟨min δ (ε/2),lt_min hδ (half_pos hε),fun q hq hdist => ?_⟩
  obtain ⟨z,hz,hode,_⟩ := exists_unique_joint_forward T β q.1 ⟨q.2,hq.2⟩
  refine ⟨⟨z,hz,hode⟩,fun γ hinit hγ t ht => ?_⟩
  have hv := hcontrol q hq (hdist.trans_le (min_le_left _ _)) γ hinit hγ
  have hεq : dist q (p,propensity T β p) < ε/2 := hdist.trans_le (min_le_right _ _)
  rw [Prod.dist_eq]
  apply max_lt
  · linarith [(hv t ht).trans_le (min_le_right _ _)]
  · apply (dist_pi_lt_iff hε).mpr
    intro i
    have hc : Continuous (fun v => propensity T β v i) :=
      (contDiff_pi.mp (contDiff_propensity T β) i).continuous
    have hw : IsJointTrajectoryOn T β γ (Icc 0 t) := ⟨fun _ hs => hγ.1 hs.1,hγ.2.mono Icc_subset_Ici_self⟩
    have herr := relaxation_error_le (x := fun u => (γ u).2 i) (f := fun u => propensity T β (γ u).1 i)
      (l := propensity T β p i) (r := ε/2) (fun _ hs => (jointTrajectory_deriv_coords hw.2 hs i).2)
      (hc.comp_continuousOn (continuous_fst.comp_continuousOn hw.2.continuousOn)) (half_pos hε).le
      (fun s hs => ((dist_le_pi_dist _ _ i).trans (hprop ((hv s hs.1).trans_le (min_le_left _ _))).le)) ht
    rw [hinit,sub_zero] at herr
    have hscale : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    have hxi : |q.2 i - propensity T β p i| < ε/2 :=
      (dist_le_pi_dist q.2 (propensity T β p) i).trans_lt ((le_max_right _ _).trans_lt hεq)
    change |(γ t).2 i - propensity T β p i| < ε
    linarith [mul_le_mul_of_nonneg_right hscale (abs_nonneg (q.2 i-propensity T β p i))]

end CQL
