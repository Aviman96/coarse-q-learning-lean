module

public import CQL.Prominence.FixedRule
public import CQL.Dynamics.OneClassStability
public import CQL.Dynamics.ConstantTargets
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases

/-! Proposition G.1, physical pp. 104–105. Fixed-rule stability on the
three-class interior, three-class zero-promotion and two-class universal
promotion reductions. The unique equilibrium is the original SVE branch. -/

@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace CQL.Prominence
variable {J : ℕ} {M : Market J} {τ : Rule J}

/-- The full phase space of the active reduced tree, including arbitrary
positive historical frequency vectors of unit sum. -/
def JointEquilibriumStability {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)
    (β : Sensitivity) (p : Valuation S) : Prop :=
  GloballyAsymptoticallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p) ∧
  LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (p,propensity T β p)

theorem interior_joint_stability (β : Sensitivity) {K : ReducedTree (Fin 3)} (hK : InteriorTree M τ K)
    (hT : 0 < frequency τ) (hT' : frequency τ < 1) :
    JointEquilibriumStability K β (fullVal M (equilibriumBranch M τ β)) := by
  let c := equilibriumBranch M τ β
  let p := fullVal M c
  have root : c = target M τ β c := equilibriumBranch_isBranch M τ β
  have hp := (interior_isSVE_iff_branch hK hT hT' β p).mpr rfl
  have hc (i : Fin 3) (hi : i ≠ 0) (v : Valuation (Fin 3)) : assessment K β v i = p i := by
    fin_cases i
    · exact (hi rfl).elim
    · exact (interior_constant_targets β hK v).1
    · exact (interior_constant_targets β hK v).2
  have gf : oneClassField K β 0 p = fun y => target M τ β y-y := by
    funext y
    have e : Function.update p 0 y = fullVal M y := by funext i; fin_cases i <;> rfl
    rw [oneClassField,e,interior_brand_target β hK hT hT']
  have den : DifferentiableAt ℝ (scalarDenom M τ β) c := (((hasDerivAt_expValue β c).add_const _).add_const _).differentiableAt
  have dt : DifferentiableAt ℝ (target M τ β) c := (differentiableAt_const _).add
    ((differentiableAt_const _).div den (scalarDenom_pos M τ β c).ne')
  have hd : HasDerivAt (oneClassField K β 0 p) (deriv (target M τ β) c-1) (p 0) := by
    rw [gf]; exact dt.hasDerivAt.sub (hasDerivAt_id c)
  exact (hp.oneClass_stability 0 hc hd (sub_neg.mpr (deriv_target_lt_one M τ β root))
    (fun w hw => (interior_isSVE_iff_branch hK hT hT' β w).mp hw)).2

theorem singleFull_joint_stability (β : Sensitivity) {K : ReducedTree (Fin 3)} (hK : SingleFullTree M K)
    (hT : frequency τ = 0) : JointEquilibriumStability K β (fullVal M (equilibriumBranch M τ β)) := by
  rw [(equilibriumBranch_isBranch M τ).endpoint (.inl hT) β]
  have hc := singleFull_targets β hK
  exact ⟨(constantTarget_dynamics K β _ hc).2.2.2.2, joint_constantTarget_localExponential hc⟩

theorem singlePair_joint_stability (β : Sensitivity) {K : ReducedTree (Fin 2)} (hK : SinglePairTree M K)
    (hT : frequency τ = 1) : JointEquilibriumStability K β (pairVal M (equilibriumBranch M τ β)) := by
  rw [(equilibriumBranch_isBranch M τ).endpoint (.inr hT) β]
  have hc := singlePair_targets β hK
  exact ⟨(constantTarget_dynamics K β _ hc).2.2.2.2, joint_constantTarget_localExponential hc⟩

end CQL.Prominence
