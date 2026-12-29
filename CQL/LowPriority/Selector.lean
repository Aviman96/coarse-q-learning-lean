module

public import CQL.Equilibrium.SingletonHitEquilibria
public import CQL.Equilibrium.SingletonSharp

/-! # The unshifted constants and the exact affine exposure of a pure rule -/

@[expose] public section
noncomputable section
namespace CQL.LowPriority
open HighSingleton Finset
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem low_data (h : Assumptions T) :
    (∀ m : Menu T.support, m ∈ competitiveRows T ↔ 2 ≤ m.val.card) ∧
    (∀ H, H ∈ hittingFamily T ↔ MinimalHit T H) ∧
    (leastSingletonMass T = univ.inf' (classes_nonempty T) (fun s => mass0 T {s})) ∧
    (leastCompetitiveMass T h = (competitiveRows T).inf'
      (competitiveRows_nonempty T h) T.parameters.mass) ∧
    0 < leastSingletonMass T ∧ 0 < leastCompetitiveMass T h ∧
    hittingGap T h = leastSingletonMass T * leastCompetitiveMass T h ∧
    0 < hittingGap T h ∧ payoffRange T = maximumPayoff T - minimumPayoff T ∧
    0 ≤ payoffRange T :=
  ⟨fun m => by simp [competitiveRows],fun _ => mem_hittingFamily T,
    rfl,rfl,leastSingletonMass_pos T h,leastCompetitiveMass_pos T h,rfl,hittingGap_pos T h,
    rfl,payoffRange_nonneg T⟩

theorem frozen_mass (a : Selector T.support) (s : S) :
    selectionMass T (pureProfile a) s =
      ∑ m : Menu T.support with s = (a m).val, T.parameters.mass m := by
  rw [selectionMass_eq_sum_univ,Finset.sum_filter]
  simp [pureProfile,mul_ite]

theorem frozen_reward (a : Selector T.support) (s : S) :
    profileRewardMass T (pureProfile a) s =
      ∑ m : Menu T.support with s = (a m).val, T.parameters.mass m * payoff0 T m.val s := by
  rw [profileRewardMass_eq_sum_univ,Finset.sum_filter]
  simp [pureProfile,mul_ite,ite_mul]

theorem exposure (h : Assumptions T) (a : Selector T.support) (s : S) (z : ℝ) :
    0 < mass0 T {s} ∧ mass0 T {s} ≤ selectionMass T (pureProfile a) s ∧
    (baseMean T (pureProfile a) s =
      (∑ m : Menu T.support with s = (a m).val, T.parameters.mass m * payoff0 T m.val s) /
        selectionMass T (pureProfile a) s) ∧
    minimumPayoff T ≤ baseMean T (pureProfile a) s ∧
    baseMean T (pureProfile a) s ≤ maximumPayoff T ∧
    selectorValues T a z s = baseMean T (pureProfile a) s +
      mass0 T {s} / selectionMass T (pureProfile a) s * z := by
  obtain ⟨hl,hu⟩ := baseMean_range T h (pureProfile a) s
  refine ⟨(mass0_pos_iff T _).mpr (h.singleton s),singletonMass_le_selection T h _ s,?_,
    hl,hu,rfl⟩
  rw [← frozen_reward]
  rfl

theorem unique_consistent (h : Assumptions T) (a : Selector T.support) (z : ℝ)
    (v : Valuation S) :
    (∀ s, v s * selectionMass (shift T z) (pureProfile a) s =
      profileRewardMass (shift T z) (pureProfile a) s) ↔ v = selectorValues T a z := by
  constructor
  · intro hv
    funext s
    have hp : 0 < selectionMass (shift T z) (pureProfile a) s :=
      selection_pos_of_singletons T h.singleton _ s
    exact mul_right_cancel₀ hp.ne' ((hv s).trans
      (selectorValues_balance T h.singleton a z s).symm)
  · rintro rfl
    exact selectorValues_balance T h.singleton a z

end CQL.LowPriority
