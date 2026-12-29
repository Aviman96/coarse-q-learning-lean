module

public import CQL.Dynamics.ConstantTargetStability
public import CQL.Core.ObjectiveBenchmarks

/-!
# Deterministic conclusions of Proposition A.8

Appendix A, lines 434–467 (physical PDF page 52). The unique equilibria
and attraction apply at the fixed sensitivity where the assessment is
constant. The four benchmark hypotheses give the explicit target vectors.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace CQL

variable {A S : Type*} [Fintype S] [DecidableEq S]

theorem constantTarget_dynamics (T : ReducedTree S) (β : Sensitivity) (c : Valuation S)
    (hc : ∀ v, assessment T β v = c) :
    let q := (c,propensity T β c)
    (∀ v, normalizedDrift T β v = 0 ↔ v = c) ∧ q ∈ jointStateDomain S ∧
      (∀ z ∈ jointStateDomain S, jointDrift T β z = 0 ↔ z = q) ∧
      GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) c ∧
      GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) q := by
  refine ⟨fun v => ?_,⟨mem_univ _,propensity_mem_positiveSimplex T β c⟩,?_,?_,?_⟩
  · rw [normalizedDrift_eq_zero_iff,IsSVE,hc]
  · rintro ⟨v,x⟩ hx
    rw [jointDrift_eq_zero_iff T β v ⟨x,hx.2⟩,IsSVE,hc]
    constructor
    · rintro ⟨rfl,rfl⟩
      rfl
    · rintro h
      have hv : v = c := congrArg Prod.fst h
      have hx' : x = propensity T β c := congrArg Prod.snd h
      exact ⟨hv,by rwa [hv]⟩
  · refine ⟨(normalized_constantTarget_localExponential hc).lyapunovStable,fun v₀ _ => ?_⟩
    obtain ⟨v,hv,hs,_⟩ := exists_unique_normalized_forward T β v₀
    exact ⟨⟨v,hv,hs⟩,fun γ _ hγ => hγ.tendsto_constantTarget hc⟩
  · refine ⟨(joint_constantTarget_localExponential hc).lyapunovStable,fun z₀ hz₀ => ?_⟩
    obtain ⟨z,hz,hs,_⟩ := exists_unique_joint_forward T β z₀.1 ⟨z₀.2,hz₀.2⟩
    exact ⟨⟨z,hz,hs⟩,fun γ _ hγ => hγ.tendsto_constantTarget hc⟩

/-- Every active class of the finest partition has the same alternative mean
at every sensitivity; a single target vector works simultaneously. -/
theorem ObjectiveModel.exists_finest_constantTarget [Fintype A] [DecidableEq A] (D : ObjectiveModel A S)
    (hρ : Function.Injective D.classOf) :
    ∃ c : Valuation D.ActiveClass, (∀ s : D.ActiveClass, ∃! a : A, D.classOf a = s.val ∧ c s = D.mean a) ∧
      ∀ (β : Sensitivity) (v : Valuation D.ActiveClass), assessment D.reducedTree β v = c := by
  choose a ha using fun s : D.ActiveClass => (D.assessment_of_finest hρ s).exists
  refine ⟨fun s => D.mean (a s),fun s => ⟨a s,⟨(ha s).1,rfl⟩,fun b hb => hρ (hb.1.trans (ha s).1.symm)⟩,
    fun β v => funext fun s => (ha s).2 β v⟩

/-- Pure exploration weights each incident menu by its mass divided by its size. -/
theorem pureExploration_stable (T : ReducedTree S) :
    let c := fun s =>
      (∑ ω ∈ menusFor T.support s, T.parameters.mass ω / (ω.val.card : ℝ) * payoff0 T ω.val s) /
      (∑ ω ∈ menusFor T.support s, T.parameters.mass ω / (ω.val.card : ℝ))
    (∀ v, assessment T 0 v = c) ∧
      let q := (c,propensity T 0 c)
      (∀ v, normalizedDrift T 0 v = 0 ↔ v = c) ∧ q ∈ jointStateDomain S ∧
        (∀ z ∈ jointStateDomain S, jointDrift T 0 z = 0 ↔ z = q) ∧
        GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T 0) c ∧
        GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T 0) q := by
  exact ⟨fun v => funext fun s => assessment_zero T v s,
    constantTarget_dynamics T 0 _ (fun v => funext fun s => assessment_zero T v s)⟩

/-- With full availability, the common target is the payoff vector at the full menu. -/
theorem fullAvailability_stable (T : ReducedTree S) (hfull : mass0 T Finset.univ = 1) (β : Sensitivity) :
    let c := payoff0 T Finset.univ
    (∀ v, assessment T β v = c) ∧
      let q := (c,propensity T β c)
      (∀ v, normalizedDrift T β v = 0 ↔ v = c) ∧ q ∈ jointStateDomain S ∧
        (∀ z ∈ jointStateDomain S, jointDrift T β z = 0 ↔ z = q) ∧
        GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) c ∧
        GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) q := by
  exact ⟨assessment_of_full_availability T hfull β,
    constantTarget_dynamics T β _ (assessment_of_full_availability T hfull β)⟩

variable [Fintype A] [DecidableEq A]

/-- Under the finest partition, the unique objective mean in each active class
gives both equilibria at every finite sensitivity. -/
theorem ObjectiveModel.finest_stable (D : ObjectiveModel A S) (hρ : Function.Injective D.classOf) :
    ∃ c : Valuation D.ActiveClass, (∀ s : D.ActiveClass, ∃! a : A, D.classOf a = s.val ∧ c s = D.mean a) ∧
      ∀ β : Sensitivity, (∀ v, assessment D.reducedTree β v = c) ∧
        let q := (c,propensity D.reducedTree β c)
        (∀ v, normalizedDrift D.reducedTree β v = 0 ↔ v = c) ∧ q ∈ jointStateDomain D.ActiveClass ∧
          (∀ z ∈ jointStateDomain D.ActiveClass, jointDrift D.reducedTree β z = 0 ↔ z = q) ∧
          GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn D.reducedTree β) c ∧
          GloballyAsymptoticallyStable (jointStateDomain D.ActiveClass) (IsJointTrajectoryOn D.reducedTree β) q := by
  obtain ⟨c,ha,hc⟩ := D.exists_finest_constantTarget hρ
  exact ⟨c,ha,fun β => ⟨hc β,constantTarget_dynamics _ β c (hc β)⟩⟩

/-- Classwise equality of objective means supplies the target on all active classes. -/
theorem ObjectiveModel.homogeneous_stable (D : ObjectiveModel A S) (c : Valuation S)
    (hmeans : ∀ a, D.mean a = c (D.classOf a)) (β : Sensitivity) :
    let target := fun s : D.ActiveClass => c s.val
    (∀ v, assessment D.reducedTree β v = target) ∧
      let q := (target,propensity D.reducedTree β target)
      (∀ v, normalizedDrift D.reducedTree β v = 0 ↔ v = target) ∧ q ∈ jointStateDomain D.ActiveClass ∧
        (∀ z ∈ jointStateDomain D.ActiveClass, jointDrift D.reducedTree β z = 0 ↔ z = q) ∧
        GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn D.reducedTree β) target ∧
        GloballyAsymptoticallyStable (jointStateDomain D.ActiveClass) (IsJointTrajectoryOn D.reducedTree β) q := by
  exact ⟨D.assessment_of_homogeneous c hmeans β,
    constantTarget_dynamics _ β _ (D.assessment_of_homogeneous c hmeans β)⟩

end CQL
