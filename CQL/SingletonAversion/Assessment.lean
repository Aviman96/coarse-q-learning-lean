module

public import CQL.SingletonAversion.Physical

/-! # Pooling a common component under a fixed profile, December 24, §5.2 -/

@[expose] public section
noncomputable section
namespace CQL.SingletonAversion
open HighSingleton

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S) (μ : PhysicalMenu A → A → ℝ) (ξ : PhysicalMenu A → ℝ)

/-- The reward-mass identity includes unselected classes. -/
theorem profile_reward (q : ChoiceProfile D.reducedSupport) (s : D.ActiveClass) :
    profileRewardMass (tree D (addCommon μ ξ)) q s =
      profileRewardMass (tree D μ) q s +
        ∑ ω ∈ menusFor D.reducedSupport s, D.fiberMass ω.val * q.val ω s * fiberMean D ξ ω := by
  change (∑ ω ∈ menusFor D.reducedSupport s, D.fiberMass ω.val * q.val ω s *
    payoff0 (tree D (addCommon μ ξ)) ω.val s) =
      (∑ ω ∈ menusFor D.reducedSupport s, D.fiberMass ω.val * q.val ω s *
        payoff0 (tree D μ) ω.val s) + _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [payoff_change D μ ξ ω s (mem_menusFor.mp hω), mul_add]

/-- Only condition on the selection of a class when its probability is positive. -/
theorem pooled_change (q : ChoiceProfile D.reducedSupport) (s : D.ActiveClass)
    (hs : 0 < selectionMass (tree D μ) q s) :
    baseMean (tree D (addCommon μ ξ)) q s - baseMean (tree D μ) q s =
      (∑ ω ∈ menusFor D.reducedSupport s, D.fiberMass ω.val * q.val ω s * fiberMean D ξ ω) /
        selectionMass (tree D μ) q s := by
  apply (eq_div_iff hs.ne').mpr
  change (profileRewardMass (tree D (addCommon μ ξ)) q s / selectionMass (tree D μ) q s -
    profileRewardMass (tree D μ) q s / selectionMass (tree D μ) q s) * _ = _
  rw [sub_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne', profile_reward,
    add_sub_cancel_left]

/-- At fixed scores and sensitivity, the weights are those of the original tree. -/
theorem assessment_change (β : Sensitivity) (v : Valuation D.ActiveClass) (s : D.ActiveClass) :
    assessment (tree D (addCommon μ ξ)) β v s - assessment (tree D μ) β v s =
      ∑ ω ∈ menusFor D.reducedSupport s, conditionalWeight (tree D μ) β v s ω * fiberMean D ξ ω := by
  refine (pooled_change D μ ξ (logitProfile D.reducedSupport β v) s
    (propensity_pos (tree D μ) β v s)).trans ?_
  simp only [Finset.sum_div, conditionalWeight, div_mul_eq_mul_div]
  rfl

variable (T : ReducedTree S)

/-- The effective shift for a class is proportional to the share of its
observations that come from singleton class menus. -/
theorem assessment_shift (z : ℝ) (β : Sensitivity) (v : Valuation S) (s : S) :
    assessment (shift T z) β v s = assessment T β v s + mass0 T {s} * z / propensity T β v s := by
  unfold assessment rewardMass
  rw [profileRewardMass_singletonShift, add_div]
  rfl

theorem assessment_signs (z : ℝ) (β : Sensitivity) (v : Valuation S) (s : S)
    (hs : {s} ∈ T.support.menus) :
    (0 < z → assessment T β v s < assessment (shift T z) β v s) ∧
    (z < 0 → assessment (shift T z) β v s < assessment T β v s) := by
  have hp := (mass0_pos_iff T {s}).mpr hs
  have hq := propensity_pos T β v s
  rw [assessment_shift]
  exact ⟨fun hz => lt_add_of_pos_right _ (div_pos (mul_pos hp hz) hq),
    fun hz => add_lt_of_neg_right _ (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp hz) hq)⟩

theorem assessment_unchanged (z : ℝ) (β : Sensitivity) (v : Valuation S) (s : S) :
    assessment (shift T z) β v s = assessment T β v s ↔ {s} ∉ T.support.menus ∨ z = 0 := by
  rw [assessment_shift, add_eq_left, div_eq_zero_iff, mul_eq_zero]
  have hz : mass0 T {s} = 0 ↔ {s} ∉ T.support.menus := by
    exact ⟨fun he hs => ((mass0_pos_iff T _).mpr hs).ne' he, mass0_of_notMem T⟩
  simp only [hz, (propensity_pos T β v s).ne', or_false]

end CQL.SingletonAversion
