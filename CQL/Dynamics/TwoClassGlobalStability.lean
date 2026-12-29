module

public import CQL.Dynamics.TwoClassNormalizedStability
public import CQL.Dynamics.TwoClassJointStability
public import CQL.Dynamics.ConstantTargets

/-!
# At most two classes

December 24, Corollary C.4, physical p. 75, lines 3836–3899.
Point convergence supplies global attraction under uniqueness. The two
Lyapunov arguments apply at every unique root, including multiple zeros.
-/

@[expose] public section
noncomputable section
open Set
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- At the unique SVE, Lyapunov stability and global attraction for both
systems, with arbitrary positive initial joint frequencies in the simplex. -/
theorem twoClass_globalAsymptoticStability (T : ReducedTree S) (β : Sensitivity)
    (p : Valuation S) (hcard : Fintype.card S ≤ 2) (hp : IsSVE T β p)
    (unique : ∀ w, IsSVE T β w → w = p) :
    GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) p ∧
    GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β)
      (p, propensity T β p) := by
  by_cases e : Fintype.card S = 2
  · obtain ⟨s,t,hst,huniv⟩ :=
      Finset.card_eq_two.mp (show (Finset.univ : Finset S).card = 2 from e)
    have h : TwoClasses S := ⟨s,t,hst,fun i => by
      have hm := Finset.mem_univ i
      rwa [huniv, Finset.mem_insert, Finset.mem_singleton] at hm⟩
    have conv := twoClass_pointConvergent T β hcard
    refine ⟨⟨h.normalized_lyapunov T β hp unique, fun q _ => ?_⟩,
      ⟨h.joint_lyapunov T β hp unique, fun q hq => ?_⟩⟩
    · refine ⟨(conv.1 q).1, fun v h0 hv => ?_⟩
      obtain ⟨w, hw, hl⟩ := (conv.1 q).2 v h0 hv
      rwa [unique w hw] at hl
    · refine ⟨(conv.2 q hq).1, fun z h0 hz => ?_⟩
      obtain ⟨w, hw, hl⟩ := (conv.2 q hq).2 z h0 hz
      rwa [unique w hw] at hl
  · have one : Fintype.card S ≤ 1 := by omega
    obtain ⟨s⟩ := T.support.nonempty_class
    have const (v : Valuation S) : assessment T β v = p := by
      have he : v = fun i => p i + (v s - p s) := by
        funext i
        rw [Finset.card_le_one.mp one i (Finset.mem_univ _) s (Finset.mem_univ _)]
        rw [add_comm, sub_add_cancel]
      exact (congrArg (assessment T β) he).trans ((assessment_add_const T β p _).trans hp.symm)
    exact (constantTarget_dynamics T β p const).2.2.2

/-- Both sentences of Corollary C.4. The first requires no uniqueness. -/
theorem twoClass_convergence_and_stability (T : ReducedTree S) (β : Sensitivity)
    (hcard : Fintype.card S ≤ 2) :
    PointConvergent T β ∧
    ∀ p : Valuation S, IsSVE T β p → (∀ w, IsSVE T β w → w = p) →
      GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn T β) p ∧
      GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β)
        (p, propensity T β p) :=
  ⟨twoClass_pointConvergent T β hcard, fun p => twoClass_globalAsymptoticStability T β p hcard⟩

end CQL
