module

public import CQL.Dynamics.ConstantTargetStability
public import CQL.Prominence.Trees

/-! Transfer between actual reduced trees with a bijection of active labels.
The premise contains only menu probabilities and available incidence payoffs. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL
variable {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]

/-- The probability and payoff primitives under a change of active-class names. -/
def TableRelabel (U : ReducedTree S) (T : ReducedTree I) (e : S ≃ I) : Prop :=
  (∀ w : Finset S, mass0 U w = mass0 T (w.image e)) ∧ ∀ (w : Menu U.support) (i : S), i ∈ w.val →
    payoff0 U w.val i = payoff0 T (w.val.image e) (e i)

namespace TableRelabel
variable {U : ReducedTree S} {T : ReducedTree I} {e : S ≃ I}

omit [Fintype S] [Fintype I] in
private theorem logit_relabel (e : S ≃ I) (β : Sensitivity) (v : Valuation S) (w : Finset S) (i : S) :
    logit β (v ∘ e.symm) (w.image e) (e i) = logit β v w i := by
  have mem : e i ∈ w.image e ↔ i ∈ w := by simp
  simp [logit,logitDenom,mem,Finset.sum_image e.injective.injOn]

omit [DecidableEq S] in
private theorem sum_rows (e : S ≃ I) (F : Finset I → ℝ) : ∑ w, F w = ∑ w : Finset S, F (w.image e) := by
  simpa only [Equiv.finsetCongr_apply,Finset.map_eq_image,Equiv.coe_toEmbedding] using (e.finsetCongr.sum_comp F).symm

theorem propensity_eq (h : TableRelabel U T e) (β : Sensitivity) (v : Valuation S) (i : S) :
    propensity T β (v ∘ e.symm) (e i) = propensity U β v i := by
  rw [Prominence.propensity_rows,Prominence.propensity_rows,sum_rows e]
  exact Finset.sum_congr rfl fun w _ => by rw [← h.1 w,logit_relabel]

theorem rewardMass_eq (h : TableRelabel U T e) (β : Sensitivity) (v : Valuation S) (i : S) :
    rewardMass T β (v ∘ e.symm) (e i) = rewardMass U β v i := by
  rw [Prominence.rewardMass_rows,Prominence.rewardMass_rows,sum_rows e]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← h.1 w,logit_relabel]
  by_cases hw : w ∈ U.support.menus
  · by_cases hi : i ∈ w
    · rw [← h.2 ⟨w,hw⟩ i hi]
    · simp [logit_of_notMem _ _ hi]
  · simp [mass0_of_notMem U hw]

theorem assessment_eq (h : TableRelabel U T e) (β : Sensitivity) (v : Valuation S) (i : S) :
    assessment T β (v ∘ e.symm) (e i) = assessment U β v i := by
  unfold assessment
  rw [h.propensity_eq,h.rewardMass_eq]

def state (e : S ≃ I) (z : Valuation S × Valuation S) : Valuation I × Valuation I :=
  (z.1 ∘ e.symm,z.2 ∘ e.symm)

omit [DecidableEq S] [DecidableEq I] in
private theorem state_isometry (e : S ≃ I) : Isometry (state e) := by
  have hi : Isometry (fun v : Valuation S => v ∘ e.symm) :=
    (IsometryEquiv.piCongrLeft' (Y := fun _ : S => ℝ) e).isometry
  exact hi.prodMap hi

omit [DecidableEq S] [DecidableEq I] in
private theorem state_mem (e : S ≃ I) {z : Valuation S × Valuation S} (hz : z ∈ jointStateDomain S) :
    state e z ∈ jointStateDomain I := by
  refine ⟨trivial,fun i => hz.2.1 (e.symm i),?_⟩
  exact (e.symm.sum_comp z.2).trans hz.2.2

theorem trajectory (h : TableRelabel U T e) {β : Sensitivity} {z : ℝ → Valuation S × Valuation S}
    (hz : IsJointTrajectoryOn U β z (Ici 0)) : IsJointTrajectoryOn T β (state e ∘ z) (Ici 0) := by
  refine ⟨fun _ ht => state_mem e (hz.1 ht),fun t ht => ?_⟩
  apply HasDerivWithinAt.prodMk
  · apply hasDerivWithinAt_pi.mpr
    intro i
    obtain ⟨s,rfl⟩ := e.surjective i
    have H := (jointTrajectory_deriv_coords hz.2 ht s).1
    simpa only [Function.comp_apply,state,jointDrift,normalizedDrift,Pi.sub_apply,h.propensity_eq,h.assessment_eq,e.symm_apply_apply] using H
  · apply hasDerivWithinAt_pi.mpr
    intro i
    obtain ⟨s,rfl⟩ := e.surjective i
    have H := (jointTrajectory_deriv_coords hz.2 ht s).2
    simpa only [Function.comp_apply,state,jointDrift,Pi.sub_apply,h.propensity_eq,e.symm_apply_apply] using H

private theorem state_equilibrium (h : TableRelabel U T e) (β : Sensitivity) (v : Valuation I) :
    state e (v ∘ e,propensity U β (v ∘ e)) = (v,propensity T β v) := by
  have val : (v ∘ e) ∘ e.symm = v := by funext i; simp
  refine Prod.ext val (funext fun i => ?_)
  obtain ⟨s,rfl⟩ := e.surjective i
  change propensity U β (v ∘ e) (e.symm (e s)) = propensity T β v (e s)
  rw [e.symm_apply_apply,← h.propensity_eq β (v ∘ e),val]

/-- Bijective relabeling preserves the entire fixed-point equation. -/
theorem sve_iff (h : TableRelabel U T e) (β : Sensitivity) (v : Valuation S) :
    IsSVE U β v ↔ IsSVE T β (v ∘ e.symm) := by
  constructor
  · intro hv
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [h.assessment_eq]
    simpa only [Function.comp_apply,e.symm_apply_apply] using congrFun hv i
  · intro hv
    funext i
    rw [← h.assessment_eq β v i]
    simpa only [Function.comp_apply,e.symm_apply_apply] using congrFun hv (e i)

theorem joint_global (h : TableRelabel U T e) (β : Sensitivity) (v : Valuation I)
    (stable : GloballyAsymptoticallyStable (jointStateDomain I) (IsJointTrajectoryOn T β) (v,propensity T β v)) :
    GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn U β) (v ∘ e,propensity U β (v ∘ e)) := by
  let p := (v ∘ e,propensity U β (v ∘ e))
  have he : state e p = (v,propensity T β v) := h.state_equilibrium β v
  have exists_path (q) (hq : q ∈ jointStateDomain S) : ∃ z, z 0 = q ∧ IsJointTrajectoryOn U β z (Ici 0) := by
    obtain ⟨z,h0,hz,_⟩ := exists_unique_joint_forward U β q.1 ⟨q.2,hq.2⟩
    exact ⟨z,h0,hz⟩
  rw [← he] at stable
  have hi := state_isometry e
  constructor
  · intro ε hε
    obtain ⟨δ,hδ,hs⟩ := stable.1 ε hε
    refine ⟨δ,hδ,fun q hq hnear => ⟨exists_path q hq,fun z eq hz t ht => ?_⟩⟩
    have st := (hs (state e q) (state_mem e hq) ((hi.dist_eq q p).trans_lt hnear)).2
      (state e ∘ z) (congrArg (state e) eq) (h.trajectory hz) t ht
    exact (hi.dist_eq (z t) p).symm.trans_lt st
  · intro q hq
    refine ⟨exists_path q hq,fun z eq hz => ?_⟩
    exact hi.tendsto_nhds_iff.mpr ((stable.2 (state e q) (state_mem e hq)).2 (state e ∘ z)
      (congrArg (state e) eq) (h.trajectory hz))

/-- Reindexing is an isometry, hence it preserves the same local constants
and exponential rate for the original joint trajectories. -/
theorem joint_exponential (h : TableRelabel U T e) (β : Sensitivity) (v : Valuation I)
    (stable : LocallyExponentiallyStable (jointStateDomain I) (IsJointTrajectoryOn T β) (v,propensity T β v)) :
    LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn U β) (v ∘ e,propensity U β (v ∘ e)) := by
  let p := (v ∘ e,propensity U β (v ∘ e))
  have he : state e p = (v,propensity T β v) := h.state_equilibrium β v
  rw [← he] at stable
  obtain ⟨δ,hδ,C,hC,α,hα,H⟩ := stable
  refine ⟨δ,hδ,C,hC,α,hα,fun q hq hnear => ⟨?_,?_⟩⟩
  · obtain ⟨z,h0,hz,_⟩ := exists_unique_joint_forward U β q.1 ⟨q.2,hq.2⟩
    exact ⟨z,h0,hz⟩
  · intro z eq hz t ht
    have hi := state_isometry e
    have B := (H (state e q) (state_mem e hq) ((hi.dist_eq q p).trans_lt hnear)).2
      (state e ∘ z) (congrArg (state e) eq) (h.trajectory hz) t ht
    simpa only [Function.comp_apply,hi.dist_eq] using B

end TableRelabel
end CQL
