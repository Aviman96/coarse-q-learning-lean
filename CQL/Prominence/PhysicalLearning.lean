module

public import CQL.Prominence.PhysicalReduction
public import CQL.Prominence.FixedRuleStability
public import CQL.Probability.RelabeledLearning
import Mathlib.Tactic.FinCases

/-! Proposition G.1, physical pp. 104–105. The physical stationary market
has a unique stable learning limit at every finite sensitivity and every
stationary rule, including both endpoints. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace CQL.Prominence.Physical
open Probability
variable {J : ℕ} (M : Market J) (τ : Rule J) (K : WithinClassKernel (@classOf J)) (β : Sensitivity)

/-- Restrict the full H,C,O valuation to the actual active classes. -/
def valuation : Valuation (market M τ K).ActiveClass :=
  (market M τ K).restrictValuation (fullVal M (equilibriumBranch M τ β))

private theorem transfer {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
    {U : ReducedTree S} {T : ReducedTree I} {e : S ≃ I} (h : TableRelabel U T e) (v : Valuation I)
    (uniq : ∀ z, IsSVE T β z ↔ z = v) (stable : JointEquilibriumStability T β v) :
    (∀ z, IsSVE U β z ↔ z = v ∘ e) ∧ JointEquilibriumStability U β (v ∘ e) := by
  refine ⟨?_,h.joint_global β v stable.1,h.joint_exponential β v stable.2⟩
  intro z
  rw [h.sve_iff,uniq]
  constructor
  · intro eq
    funext i
    simpa only [Function.comp_apply,e.symm_apply_apply] using congrFun eq (e i)
  · rintro rfl
    funext i
    simp

private theorem conclusions :
    (∀ z, IsSVE (market M τ K).reducedTree β z ↔ z = valuation M τ K β) ∧
    JointEquilibriumStability (market M τ K).reducedTree β (valuation M τ K β) := by
  obtain hT | hT := (frequency_nonneg τ).eq_or_lt
  · obtain ⟨T,ht⟩ := singleFullTree_exists M
    exact transfer β (zero_relabel M τ K hT.symm ht) _ (singleFull_isSVE_iff_branch ht hT.symm β)
      (singleFull_joint_stability β ht hT.symm)
  obtain hT' | hT' := (frequency_le_one M τ).lt_or_eq
  · have ht := interiorTree_spec M τ hT hT'
    exact transfer β (interior_relabel M τ K hT hT' ht) _ (interior_isSVE_iff_branch ht hT hT' β)
      (interior_joint_stability β ht hT hT')
  · obtain ⟨T,ht⟩ := singlePairTree_exists M
    have e : valuation M τ K β = pairVal M (equilibriumBranch M τ β) ∘ pairEquiv M τ K hT' := by
      funext i
      have hn : i.val ≠ 1 := by simpa [hT'] using (active M τ K i.val).mp i.property
      change fullVal M _ i.val = pairVal M _ (if i.val = 0 then 0 else 1)
      generalize i.val = j at hn ⊢
      fin_cases j <;> first | rfl | exact (hn rfl).elim
    rw [e]
    exact transfer β (one_relabel M τ K hT' ht) _ (singlePair_isSVE_iff_branch ht hT' β)
      (singlePair_joint_stability β ht hT')

/-- All stationary valuations of the actual active physical system. -/
theorem sve_iff (z : Valuation (market M τ K).ActiveClass) :
    IsSVE (market M τ K).reducedTree β z ↔ z = valuation M τ K β :=
  (conclusions M τ K β).1 z

theorem global : GloballyAsymptoticallyStable (jointStateDomain (market M τ K).ActiveClass)
    (IsJointTrajectoryOn (market M τ K).reducedTree β)
    (valuation M τ K β,propensity (market M τ K).reducedTree β (valuation M τ K β)) :=
  (conclusions M τ K β).2.1

theorem local_exponential : LocallyExponentiallyStable (jointStateDomain (market M τ K).ActiveClass)
    (IsJointTrajectoryOn (market M τ K).reducedTree β)
    (valuation M τ K β,propensity (market M τ K).reducedTree β (valuation M τ K β)) :=
  (conclusions M τ K β).2.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {R : RewardLaws (Alternative J)} {X : Draws Ω (Alternative J) (Fin 3)}
  {κ : Prior (Fin 3)} {v₀ : Valuation (Fin 3)} {M₂ : ℝ}

/-- The true hidden draws, implemented alternative, realized noisy payoff,
arbitrary positive prior counts, historical valuations and active frequencies. -/
theorem learning (hs : ObjectiveSampling (market M τ K) R X P β κ v₀)
    (hm : RewardMoments (market M τ K) R M₂) :
    ConvergesTo (market M τ K) X P β κ v₀ (valuation M τ K β) :=
  hs.joint_converges_of_global_stability hm (global M τ K β)

end CQL.Prominence.Physical
