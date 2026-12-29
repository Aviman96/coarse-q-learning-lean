module

public import CQL.Equilibrium.HighSensitivity

/-! # The finite profile and payoff conventions in Appendix B -/

@[expose] public section
noncomputable section
namespace CQL.ValuationLimits
open Set
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem support_conditions :
    (Set.univ : Set (Menu T.support)).Finite ∧
    (∀ m : Menu T.support, 0 < T.parameters.mass m) ∧
    (∀ s : S, (menusFor T.support s).Nonempty) ∧
    ∑ m, T.parameters.mass m = 1 :=
  ⟨finite_univ,T.parameters.mass_pos,menusFor_nonempty _,T.parameters.sum_mass⟩

theorem assessment_system (β : Sensitivity) (v : Valuation S) (s : S) :
    Feasible (H := T.support) (fun m i => logit β v m.val i) ∧
    (∀ m : Menu T.support, logit β v m.val s = if s ∈ m.val then
      Real.exp (β * v s) / (∑ i ∈ m.val, Real.exp (β * v i)) else 0) ∧
    (propensity T β v s =
      ∑ m ∈ menusFor T.support s, T.parameters.mass m * logit β v m.val s) ∧
    0 < propensity T β v s ∧
    (∀ m, conditionalWeight T β v s m =
      T.parameters.mass m * logit β v m.val s / propensity T β v s) ∧
    (∀ m, 0 < conditionalWeight T β v s m ↔ s ∈ m.val) ∧
    (∑ m ∈ menusFor T.support s, conditionalWeight T β v s m) = 1 ∧
    assessment T β v s =
      ∑ m ∈ menusFor T.support s, conditionalWeight T β v s m * payoff0 T m.val s :=
  ⟨logit_feasible _ _ _,fun _ => rfl,rfl,propensity_pos ..,fun _ => rfl,
    conditionalWeight_pos_iff T β v s,sum_conditionalWeight ..,assessment_eq_weightedSum ..⟩

theorem ve_convention (v : Valuation S) (q : ChoiceProfile T.support) :
    IsVE T v q ↔
      (∀ m s, 0 < q.val m s → s ∈ m.val ∧ ∀ r ∈ m.val, v r ≤ v s) ∧
      ∀ s, 0 < selectionMass T q s →
        v s = (∑ m ∈ menusFor T.support s, T.parameters.mass m * q.val m s *
          payoff0 T m.val s) / selectionMass T q s :=
  isVE_iff_greedy_and_positiveMass_consistency T v q

theorem zero_frequency (q : ChoiceProfile T.support) (s : S)
    (h : selectionMass T q s = 0) :
    (∀ m, q.val m s = 0) ∧
    (∀ a : ℝ, a * selectionMass T q s = profileRewardMass T q s) := by
  refine ⟨fun m => ?_,balance_of_zero T q s h⟩
  by_cases hs : s ∈ m.val
  · exact (selectionMass_eq_zero_iff T q s).mp h m (mem_menusFor.mpr hs)
  · exact q.of_notMem m hs

/-- The same optimal profile survives any simultaneous downward changes
on unused classes. The bound is needed only for menu optimality. -/
theorem lower_unused {v w : Valuation S} {q : ChoiceProfile T.support}
    (hv : IsVE T v q) (hl : w ≤ v)
    (he : ∀ s, 0 < selectionMass T q s → w s = v s) : IsVE T w q := by
  have hc := (isVE_iff_greedy_and_positiveMass_consistency T v q).mp hv
  apply (isVE_iff_greedy_and_positiveMass_consistency T w q).mpr
  refine ⟨?_,fun s hs => (he s hs).trans (hc.2 s hs)⟩
  intro m s hs
  have hp : 0 < selectionMass T q s :=
    (selectionMass_nonneg T q s).lt_of_ne (fun h => hs.ne ((zero_frequency T q s h.symm).1 m).symm)
  obtain ⟨hm,hmax⟩ := hc.1 m s hs
  exact ⟨hm,fun r hr => (hl r).trans ((hmax r hr).trans_eq (he s hp).symm)⟩

theorem fixed_and_outer (β : Sensitivity) :
    (payoffBox T = Set.Icc (payoffMin T) (payoffMax T)) ∧
    (veSet T = {v | ∃ q, IsVE T v q}) ∧
    (sveSet T β = {v ∈ payoffBox T | v = assessment T β v}) ∧
    (lsveSet T = ⋂ B : {b : Sensitivity // 0 < b},
        closure (⋃ (b : Sensitivity) (_ : B.val ≤ b), sveSet T b)) :=
  ⟨rfl,rfl,Set.ext (mem_sveSet_iff T β),lsveSet_eq_iInter_closure T⟩

end CQL.ValuationLimits
