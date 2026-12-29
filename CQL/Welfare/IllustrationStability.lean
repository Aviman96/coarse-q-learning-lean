module

public import CQL.Welfare.IllustrationEquilibrium
public import CQL.Dynamics.OneClassStability

/-! Appendix F.10, physical pp. 103–104. The actual scalar slope is strictly
negative at the unique fixed point. Both systems are locally exponential and
globally asymptotically stable from all allowed initial states. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.ConflictingMenus.Illustration
open Label

theorem stability (β : Sensitivity) (p : Valuation Label) (hp : IsSVE illustration.tree β p) :
    GloballyAsymptoticallyStable univ (IsNormalizedTrajectoryOn illustration.tree β) p ∧
    LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn illustration.tree β) p ∧
    GloballyAsymptoticallyStable (jointStateDomain Label) (IsJointTrajectoryOn illustration.tree β) (p,propensity illustration.tree β p) ∧
    LocallyExponentiallyStable (jointStateDomain Label) (IsJointTrajectoryOn illustration.tree β) (p,propensity illustration.tree β p) := by
  obtain ⟨peq,root⟩ := (sve_iff β).mp hp
  have constant (i : Label) (hi : i ≠ C) (w : Valuation Label) : assessment illustration.tree β w i = p i := by
    cases i with
    | A => exact (constant_targets β w).1.trans (congrFun peq A).symm
    | B => exact (constant_targets β w).2.trans (congrFun peq B).symm
    | C => exact (hi rfl).elim
  have field : oneClassField illustration.tree β C p = fun y => target β y-y := by
    funext y
    have e : Function.update p C y = illustration.scores y := by
      funext i; cases i with
      | A => exact congrFun peq A
      | B => exact congrFun peq B
      | C => simp [Family.scores]
    rw [oneClassField,e,assessment_C]
  have hd : HasDerivAt (oneClassField illustration.tree β C p) (deriv (target β) (p C)-1) (p C) := by
    rw [field]
    exact (differentiableAt_target β (p C)).hasDerivAt.sub (hasDerivAt_id _)
  obtain ⟨c,heq,_,_⟩ := equilibrium β
  obtain ⟨⟨a,b⟩,c⟩ := hp.oneClass_stability C constant hd (sub_neg.mpr (deriv_target_lt_one β root))
    (fun w hw => ((heq w).mp hw).trans ((heq p).mp hp).symm)
  exact ⟨a,b,c⟩

end CQL.ConflictingMenus.Illustration
