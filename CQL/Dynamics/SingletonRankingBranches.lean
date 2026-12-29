module

public import CQL.Equilibrium.SingletonRanking
public import CQL.Dynamics.CoveredSingleton
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Perm

/-! Proposition D.13(ii), physical p. 80. For each fixed low shift, the finite
ranking family admits one common high-sensitivity threshold. -/
@[expose] public section
noncomputable section

open Filter Set
open scoped Topology
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

omit [DecidableEq S] in
private theorem order_neighborhood {r : ClassRanking S} {v : Valuation S} (rep : Represents r v) :
    {w | Represents r w} ∈ 𝓝 v := by
  have strict (i j : S) : ∀ᶠ w : Valuation S in 𝓝 v, r i < r j → w i < w j := by
    by_cases h : r i < r j
    · filter_upwards [((continuous_apply i).tendsto v).eventually_lt ((continuous_apply j).tendsto v) ((rep i j).1 h)] with w hw
      exact fun _ => hw
    · exact .of_forall fun _ h' => (h h').elim
  have eventual : ∀ᶠ w : Valuation S in 𝓝 v, ∀ i j, r i < r j → w i < w j :=
    eventually_all.mpr fun i => eventually_all.mpr (strict i)
  filter_upwards [eventual] with w hw
  intro i j
  refine ⟨hw i j,fun h => ?_⟩
  rcases lt_trichotomy (r i) (r j) with lt | eq | gt
  · exact lt
  · exact (h.ne (congrArg w (r.injective eq))).elim
  · exact (h.not_gt (hw j i gt)).elim

/-- The selected SVE themselves, one per ranking and exactly n! such distinct
witnesses, with one common cutoff, disjoint ambient neighborhoods, convergence,
local uniqueness and exponential stability of both fields. -/
def RankingBranches (T : ReducedTree S) (v : ClassRanking S → Valuation S) : Prop :=
  ∃ (U : ClassRanking S → Set (Valuation S)) (path : ClassRanking S → Sensitivity → Valuation S) (b : Sensitivity),
    (∀ r, U r ∈ 𝓝 (v r) ∧ Tendsto (path r) atTop (𝓝 (v r))) ∧
    Pairwise (fun i j => Disjoint (U i) (U j)) ∧ ∀ β ≥ b,
      (range (fun r => path r β)).ncard = (Fintype.card S).factorial ∧
      ∀ r, path r β ∈ U r ∧ Represents r (path r β) ∧ IsSVE T β (path r β) ∧
        (∀ w ∈ U r, IsSVE T β w → w = path r β) ∧
        LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) (path r β) ∧
        LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (path r β,propensity T β (path r β))

/-- A finite family of distinct represented orders gives the factorial conclusion
with an environment-specific cutoff after fixing all of its strict VE. -/
theorem ranking_branches_of_strict (single : ∀ s : S, {s} ∈ T.support.menus)
    (v : ClassRanking S → Valuation S) (rep : ∀ r, Represents r (v r))
    (strict : ∀ r, IsStrictVE T (v r)) : RankingBranches T v := by
  classical
  have strictMenu (r : ClassRanking S) : MenuWiseStrict T.support (v r) := by
    obtain ⟨a,hs,_,_⟩ := strict r
    exact (menuWiseStrict_iff_exists_strictSelector _ _).2 ⟨a,hs⟩
  have equilibrium (r : ClassRanking S) : v r ∈ veSet T := ((isStrictVE_iff T (v r)).1 (strict r)).1
  have per (r : ClassRanking S) := covered_strict_branch T single (strictMenu r) (equilibrium r)
  choose U b path hU hl hall using per
  let V := fun r => U r ∩ {w | Represents r w}
  have nhd (r : ClassRanking S) : V r ∈ 𝓝 (v r) := inter_mem (hU r) (order_neighborhood (rep r))
  have disj : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hne
    exact disjoint_left.2 fun _ hi hj => hne (hi.2.ranking_unique hj.2)
  have one (r : ClassRanking S) : ∀ᶠ β in atTop, b r ≤ β ∧ path r β ∈ V r :=
    (eventually_ge_atTop (b r)).and ((hl r).eventually (nhd r))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (eventually_all.mpr one)
  refine ⟨V,path,B,fun r => ⟨nhd r,hl r⟩,disj,fun β hβ => ?_⟩
  have injective : Function.Injective (fun r => path r β) := by
    intro i j he
    change path i β = path j β at he
    exact (hB β hβ i).2.2.ranking_unique (he.symm ▸ (hB β hβ j).2.2)
  refine ⟨?_,fun r => ?_⟩
  · rw [ncard_range_of_injective injective,Nat.card_eq_fintype_card]
    exact Fintype.card_equiv (Fintype.equivFin S)
  · obtain ⟨hb,member⟩ := hB β hβ r
    obtain ⟨_,eq,unique,stable⟩ := hall r β hb
    exact ⟨member,member.2,eq,fun w hw => unique w hw.1,stable⟩

/-- D.13.p4 and p5, including all named rankings and both physical dynamics. -/
theorem near_low_branches (full : FullMonotone T) (two : 2 ≤ Fintype.card S) (hc : 0 < shareMargin T)
    {z : ℝ} (hz : z < -(2*magnitude T/shareMargin T)) :
    (∀ r, Represents r (rankingValues T r z) ∧ IsStrictVE (shift T z) (rankingValues T r z)) ∧
    RankingBranches (shift T z) (fun r => rankingValues T r z) := by
  have source := ranking_near_low T full two hc hz
  exact ⟨source,ranking_branches_of_strict (shift T z) (full.assumptions T two).singleton _ (fun r => (source r).1) (fun r => (source r).2)⟩

end CQL.HighSingleton
