module

public import CQL.Dynamics.TwoClassResidual
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.Linarith

/-! Corollary C.4, first sentence, and C.5's two-class obstruction to cycling.
The original joint frequency settles because away from the finite set of SVE
propensities a fixed frequency eventually allows only one crossing direction. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]
namespace TwoClasses
variable (h : TwoClasses S) (T : ReducedTree S) (β : Sensitivity)

include h in
theorem joint_tendsto {z : ℝ → Valuation S × Valuation S} (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    ∃ p, IsSVE T β p ∧ Tendsto z atTop (𝓝 (p,propensity T β p)) := by
  let x (t : ℝ) := (z t).2 h.first
  let residual (t : ℝ) := binaryResidual T (z t)
  let drift (t : ℝ) := propensity T β (z t).1 h.first - x t
  let levels := (fun p => propensity T β p h.first) '' {p | IsSVE T β p}
  have finite : levels.Finite := (h.finite_equilibria T β).image _
  have hp : Continuous (fun v => propensity T β v h.first) :=
    (continuous_apply h.first).comp (contDiff_propensity T β).continuous
  have he : Tendsto residual atTop (𝓝 0) := h.residual_tendsto T β hz
  have fixed (r : ℝ) : Tendsto (fun t => propensity T β (h.valuationAt T (residual t) r) h.first - r)
      atTop (𝓝 (propensity T β (h.valuationAt T 0 r) h.first - r)) := by
    apply Tendsto.sub_const
    apply (hp.tendsto _).comp
    apply tendsto_pi_nhds.mpr
    intro i
    exact tendsto_const_nhds.add ((tendsto_const_nhds.add (tendsto_pi_nhds.mp he i)).div_const _)
  have atContact {t r : ℝ} (ht : 0 ≤ t) (e : x t = r) :
      drift t = propensity T β (h.valuationAt T (residual t) r) h.first - r := by
    subst r
    exact congrArg (fun v => propensity T β v h.first - x t) (h.valuation_eq T (hz.1 ht).2)
  have sign (r : ℝ) (hr : r ∈ levelsᶜ) : (∀ᶠ t in atTop, x t = r → drift t < 0) ∨
      (∀ᶠ t in atTop, x t = r → 0 < drift t) := by
    by_cases inRange : r ∈ Ioo 0 1
    · have hne : propensity T β (h.valuationAt T 0 r) h.first - r ≠ 0 := by
        intro e
        have eq := sub_eq_zero.mp e
        exact hr ⟨_,h.equilibrium_of_frequency_fixed T β inRange eq,eq⟩
      rcases lt_or_gt_of_ne hne with hn | hp'
      · left
        filter_upwards [(fixed r).eventually_lt_const hn,eventually_ge_atTop (0 : ℝ)] with t hv ht eq
        exact (atContact ht eq).trans_lt hv
      · right
        filter_upwards [(fixed r).eventually_const_lt hp',eventually_ge_atTop (0 : ℝ)] with t hv ht eq
        exact hv.trans_eq (atContact ht eq).symm
    · left
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht eq
      exact (inRange (eq ▸ h.freq_mem_interval (hz.1 ht).2)).elim
  obtain ⟨l,hl⟩ := scalar_tendsto_of_contact (finite.countable.dense_compl ℝ)
    (u := x) (du := drift) (fun _ ht => (jointTrajectory_deriv_coords hz.2 ht h.first).2) sign
    ⟨1,(eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (h.freq_mem_interval (hz.1 ht).2).2.le⟩
    ⟨0,(eventually_ge_atTop (0 : ℝ)).mono fun _ ht => (h.freq_mem_interval (hz.1 ht).2).1.le⟩
  have xlim : Tendsto (fun t => (z t).2) atTop (𝓝 (h.frequenciesAt l)) := by
    have H : Tendsto (fun t => h.frequenciesAt (x t)) atTop (𝓝 (h.frequenciesAt l)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      by_cases hi : i = h.first
      · simpa only [frequenciesAt,ite_eq_left hi] using hl
      · simpa only [frequenciesAt,ite_eq_right hi] using tendsto_const_nhds.sub hl
    exact H.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (h.frequencies_eq (hz.1 ht).2).symm)
  have positive (i : S) : 0 < h.frequenciesAt l i := by
    obtain ⟨d,hpos,hbound⟩ := exists_propensity_floor T β (z 0).1
    apply (lt_min ((hz.1 (show (0:ℝ) ∈ Ici 0 from le_rfl)).2.1 i) (hpos i)).trans_le
    apply ge_of_tendsto (tendsto_pi_nhds.mp xlim i)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hw : IsJointTrajectoryOn T β z (Icc 0 t) := ⟨fun _ h => hz.1 h.1,hz.2.mono Icc_subset_Ici_self⟩
    exact (hw.frequency_lower_bounds (t := t) ⟨ht,le_rfl⟩ i (fun v hv => hbound v hv i)).2
  have vlim : Tendsto (fun t => (z t).1) atTop (𝓝 (h.valuationAt T 0 l)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hz' := tendsto_const_nhds (x := binaryBase T i) |>.add
      ((tendsto_const_nhds (x := binaryOffset T i) |>.add (tendsto_pi_nhds.mp he i)).div
        (tendsto_pi_nhds.mp xlim i) (positive i).ne')
    refine hz'.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change binaryBase T i + (binaryOffset T i + binaryResidual T (z t) i) / (z t).2 i = (z t).1 i
    have eq := congrFun (h.valuation_eq T (hz.1 ht).2) i
    simpa only [valuationAt, ← h.frequencies_eq (hz.1 ht).2] using eq.symm
  exact ⟨_,hz.isSVE_of_valuation_tendsto vlim,hz.tendsto_of_valuation_tendsto vlim⟩

end TwoClasses

/-- C.4's convergence clause and C.5.p2. The unique-label case includes the
zero sensitivity and arbitrary signed payoffs. -/
theorem twoClass_pointConvergent (T : ReducedTree S) (β : Sensitivity) (hcard : Fintype.card S ≤ 2) :
    PointConvergent T β := by
  by_cases e : Fintype.card S = 2
  · obtain ⟨s,t,hst,huniv⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset S).card = 2 from e)
    let h : TwoClasses S := ⟨s,t,hst,fun i => by have hm := Finset.mem_univ i; rwa [huniv,Finset.mem_insert,Finset.mem_singleton] at hm⟩
    exact pointConvergent_of_trajectories (fun _ => h.normalized_tendsto T β) (fun _ => h.joint_tendsto T β)
  · have one : Fintype.card S ≤ 1 := by omega
    obtain ⟨s⟩ := T.support.nonempty_class
    refine oneClass_pointConvergent T β ⟨s,fun i hi => ?_⟩
    exact (hi (Finset.card_le_one.mp one i (Finset.mem_univ _) s (Finset.mem_univ _))).elim

end CQL
