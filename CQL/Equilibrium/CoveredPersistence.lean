module

public import CQL.Equilibrium.ClosestPersistence

/-! Static conclusions of Corollary B.7, Appendix lines 1239–1256, p. 62.
A winner in every focal class forces closest-menu consistency without any comparison
between winners that never compete in a common menu. -/

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology BigOperators NNReal
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S} {u : Valuation S}
  {a : Selector T.support}

/-- On coverage the closest menus of each class are exactly its won menus. -/
theorem IsStrictSelector.closest_iff_wins_of_covers (ha : IsStrictSelector T.support u a)
    (hc : CoversClasses a) (s : S) (ω : Menu T.support) :
    ω ∈ closestMenus T u s ↔ (a ω).val = s := by
  rw [ha.mem_closestMenus_iff]
  constructor
  · rintro ⟨hs, hmin⟩
    obtain ⟨ν,hν⟩ := hc s
    have h := hmin ν (hν ▸ (a ν).property)
    rw [hν] at h
    by_contra hne
    exact (ha ω s hs (fun he => hne he.symm)).not_ge h
  · intro h
    refine ⟨h ▸ (a ω).property, fun ν hν => ?_⟩
    rw [h]
    by_cases same : s = (a ν).val
    · exact same ▸ le_rfl
    · exact (ha ν s hν same).le

/-- The positive mass on a class's won menus converts VE balance into the exact
closest-loss payoff average, even for a pair of equal-valued disjoint winners. -/
theorem IsStrictSelector.closestConsistent_of_covers (ha : IsStrictSelector T.support u a)
    (hve : IsVE T u (pureProfile a)) (hc : CoversClasses a) : IsClosestConsistent T u := by
  intro s
  let D := menusFor T.support s
  let K := closestMenus T u s
  let m := T.parameters.mass
  have sel (ω : Menu T.support) : m ω * (pureProfile a).val ω s =
      (if ω ∈ K then m ω else 0) := by
    rw [pureProfile_apply]
    by_cases hw : (a ω).val = s
    · simp [hw, show ω ∈ K from (ha.closest_iff_wins_of_covers hc s ω).2 hw]
    · simp [Ne.symm hw, show ω ∉ K from fun h => hw ((ha.closest_iff_wins_of_covers hc s ω).1 h)]
  have den : selectionMass T (pureProfile a) s = closestMass T u s := by
    change ∑ ω ∈ D, m ω * (pureProfile a).val ω s = _
    simp_rw [sel]
    exact sum_on_closestMenus T u s m
  have num : profileRewardMass T (pureProfile a) s =
      ∑ ω ∈ K, m ω * payoff0 T ω.val s := by
    change ∑ ω ∈ D, m ω * (pureProfile a).val ω s * payoff0 T ω.val s = _
    simp_rw [sel, ite_mul, zero_mul]
    exact sum_on_closestMenus T u s _
  apply (eq_div_iff (closestMass_pos T u s).ne').mpr
  exact (congrArg (u s * ·) den).symm.trans ((hve.2 s).trans num)

/-- One fixed ambient region of local uniqueness and contraction for a full
high-sensitivity branch. This is the output of the B.6 closed-ball construction. -/
def HasContractingSVEBranch (T : ReducedTree S) (u : Valuation S) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ β₀ : Sensitivity, ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
    ∃ z : Sensitivity → Valuation S, Tendsto z atTop (𝓝 u) ∧ ∀ β ≥ β₀,
      z β ∈ ball u (r/2) ∧ IsSVE T β (z β) ∧
      (∀ w ∈ closedBall u r, IsSVE T β w → w = z β) ∧
      ‖z β - u‖ ≤ C * Real.exp (-((β:ℝ)*η)) ∧
      LipschitzOnWith (1/2 : ℝ≥0) (assessment T β) (closedBall u r)

/-- B.7 under coverage, including distinct winning labels tied outside common
menus. The very same branch has the geometric conclusions of B.6.p2–p4. -/
theorem IsStrictSelector.isLSVE_and_branch_of_covers (ha : IsStrictSelector T.support u a)
    (hve : IsVE T u (pureProfile a)) (hc : CoversClasses a) :
    IsLSVE T u ∧ HasContractingSVEBranch T u :=
  ⟨(ha.isLSVE_iff_closestConsistent (ha.hasUniqueClosestWinner_of_covers hc)).2
      (ha.closestConsistent_of_covers hve hc),
    ha.exists_contracting_branch (ha.hasUniqueClosestWinner_of_covers hc)
      (ha.closestConsistent_of_covers hve hc)⟩

/-- Adding every singleton to the supported menus guarantees coverage of any selector. -/
theorem coversClasses_of_fullSingletons {H : MenuSupport S} (a : Selector H)
    (hs : ∀ s : S, {s} ∈ H.menus) : CoversClasses a := by
  intro s
  let row : Menu H := ⟨{s}, hs s⟩
  exact ⟨row, Finset.mem_singleton.mp (a row).property⟩

/-- B.7 under full singleton support, allowing arbitrary additional supported menus. -/
theorem isLSVE_and_branch_of_fullSingletons (hs : ∀ s : S, {s} ∈ T.support.menus)
    (hm : MenuWiseStrict T.support u) (he : u ∈ veSet T) :
    IsLSVE T u ∧ HasContractingSVEBranch T u := by
  obtain ⟨a,ha⟩ := (menuWiseStrict_iff_exists_strictSelector _ _).mp hm
  obtain ⟨q,hq⟩ := he
  exact ha.isLSVE_and_branch_of_covers ((ha.greedy_iff q).mp hq.1 ▸ hq) (coversClasses_of_fullSingletons a hs)

end CQL
