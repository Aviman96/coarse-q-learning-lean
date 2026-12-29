module

public import CQL.Dynamics.SingletonRankingBranches

/-! Proposition D.12, Appendix pp. 79, lines 2580–2614. The printed strict
threshold also yields a valuation gap exceeding one between adjacent ranks. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem shareMargin_of_equal {m : ℝ} (same : ∀ s : S, mass0 T {s} = m) : shareMargin T = m^2 := by
  simp only [shareMargin,leastSingletonMass,largestSingletonMass,same,Finset.inf'_const,Finset.sup'_const,sub_self,sub_zero]

/-- D.12.p1–p2, including one fully specified stable SVE branch per actual strict order. -/
theorem equal_low_rankings (two : 2 ≤ Fintype.card S) {m z : ℝ} (full : MonotoneMenus T m)
    (hz : z < -((2*magnitude T+1)/m^2)) :
    (∀ r, Represents r (rankingValues T r z) ∧ IsStrictVE (shift T z) (rankingValues T r z)) ∧
    RankingBranches (shift T z) (fun r => rankingValues T r z) ∧
    ∀ (r : ClassRanking S) (i j : S), r i < r j → 1 < rankingValues T r z j-rankingValues T r z i := by
  have hm := shareMargin_of_equal T full.mass
  have positive := sq_pos_of_pos full.positive
  have hc : 0 < shareMargin T := hm ▸ positive
  have ltz : (2*magnitude T+1)/m^2 < -z := by linarith only [hz]
  have unit := (div_lt_iff₀ positive).mp ltz
  have lower : z < -(2*magnitude T/shareMargin T) := by
    rw [hm]
    linarith only [hz, div_lt_div_of_pos_right (show 2*magnitude T < 2*magnitude T+1 by linarith) positive]
  obtain ⟨ranking,branches⟩ := near_low_branches T (full.toFull T) two hc lower
  refine ⟨ranking,branches,?_⟩
  intro r i j order
  have znon : z ≤ 0 := lower.le.trans (neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num) (magnitude_nonneg T)) hc.le))
  have gap := rankingValues_gap T (full.toFull T) two hc r znon order
  rw [hm] at gap
  linarith only [gap,unit]

/-- The equal-singleton statement has an explicit, vacuous-order boundary with
one class. Its unique menu selector has positive total mass and fixed payoff balance. -/
theorem singleton_ranking_branches [Subsingleton S] :
    ∃ v : ClassRanking S → Valuation S, (∀ r, Represents r (v r) ∧ IsStrictVE T (v r)) ∧ RankingBranches T v := by
  let sel := rankingSelector T.support
  let q := fun r => pureProfile (sel r)
  let v := fun r i => profileRewardMass T (q r) i / selectionMass T (q r) i
  have one (r : ClassRanking S) (ω : Menu T.support) (i : S) : (q r).val ω i = 1 :=
    ite_eq_left (Subsingleton.elim i (sel r ω).val)
  have massOne (r : ClassRanking S) (i : S) : selectionMass T (q r) i = 1 := by
    rw [selectionMass_eq_sum_univ]
    simpa only [one,mul_one] using T.parameters.sum_mass
  have rep (r : ClassRanking S) : Represents r (v r) := by
    intro i j
    simp only [Subsingleton.elim i j,lt_self_iff_false]
  have strict (r : ClassRanking S) : IsStrictVE T (v r) := by
    have hsel : IsStrictSelector T.support (v r) (sel r) := fun _ i _ h => (h (Subsingleton.elim i _)).elim
    refine ⟨sel r,hsel,⟨(hsel.greedy_iff _).2 rfl,fun i => ?_⟩,(rep r).injective.injOn⟩
    change (profileRewardMass T (q r) i /selectionMass T (q r) i)*selectionMass T (q r) i = _
    rw [massOne,div_one,mul_one]
  have supported (i : S) : {i} ∈ T.support.menus := by
    obtain ⟨ω,hω⟩ := T.support.covers i
    have he : ω = {i} := by
      ext j
      rw [Subsingleton.elim j i]
      simp [hω.2]
    exact he ▸ hω.1
  exact ⟨v,fun r => ⟨rep r,strict r⟩,ranking_branches_of_strict T supported v rep strict⟩

end CQL.HighSingleton
