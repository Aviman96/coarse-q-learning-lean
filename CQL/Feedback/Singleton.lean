module

public import CQL.Dynamics.GroupSelection
public import CQL.Dynamics.EqualSingletonRankings
public import CQL.Equilibrium.SingletonUnequalLimit

/-!
# Strict gaps, group probabilities and nearly equal singleton masses

24 December, §3.5.1, lines 875–894, Appendix D.5, lines 5014–5121.
The high-shift comparison uses the unshifted absolute payoff maximum and
the December mixing threshold. The general group argument needs no
monotonicity of the menu law.
-/

@[expose] public section
noncomputable section

open Finset Filter
open scoped Topology
namespace CQL.Feedback

open HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- The primitive condition, using positive probabilities of nonempty menus.
The convention of zero mass on the empty menu adds no restriction. -/
theorem fullMonotone_iff :
    FullMonotone T ↔ (∀ a : Finset S, a.Nonempty → 0 < mass0 T a) ∧
      ∀ a b : Finset S, a.Nonempty → a ⊆ b → mass0 T a ≤ mass0 T b := by
  refine ⟨fun h => ⟨fun a ha => (mass0_pos_iff T a).mpr (h.full a ha),
    fun a b _ => h.monotone a b⟩, ?_⟩
  rintro ⟨hp, hm⟩
  refine ⟨fun a ha => (mass0_pos_iff T a).mp (hp a ha), fun a b hab => ?_⟩
  by_cases ha : a.Nonempty
  · exact hm a b ha hab
  · rw [mass0_of_notMem T (fun h => ha (T.support.menu_ne a h))]
    by_cases hb : b ∈ T.support.menus
    · exact ((mass0_pos_iff T b).mpr hb).le
    · exact (mass0_of_notMem T hb).ge

/-- All extrema in (D.15) are attained. The payoff bound is evaluated
on the original table for every value of the common shift. -/
theorem nearParameters (full : FullMonotone T) (two : 2 ≤ Fintype.card S) :
    Assumptions T ∧ 0 < leastSingletonMass T ∧
    (∃ i, leastSingletonMass T = mass0 T {i}) ∧
    (∃ j, largestSingletonMass T = mass0 T {j}) ∧
    (∀ i, leastSingletonMass T ≤ mass0 T {i} ∧ mass0 T {i} ≤ largestSingletonMass T) ∧
    shareMargin T = (leastSingletonMass T)^2 - (largestSingletonMass T - leastSingletonMass T) ∧
    (0 < shareMargin T ↔ largestSingletonMass T - leastSingletonMass T < (leastSingletonMass T)^2) ∧
    (∀ i : Incidence T.support, |T.parameters.payoff i| ≤ magnitude T) ∧
    (∃ i : Incidence T.support, magnitude T = |T.parameters.payoff i|) ∧
    (∀ (z : ℝ) (a : Finset S), mass0 (shift T z) a = mass0 T a) ∧
    (∀ (z : ℝ) (ω : Menu T.support) (s : S), payoff0 (shift T z) ω.val s =
      payoff0 T ω.val s + if ω.val = {s} then z else 0) := by
  have h := full.assumptions T two
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (classes_nonempty T) (fun s => mass0 T {s})
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (classes_nonempty T) (fun s => mass0 T {s})
  refine ⟨h, leastSingletonMass_pos T h, ⟨i, hi⟩, ⟨j, hj⟩,
    fun s => ⟨leastSingletonMass_le T s, mass_le_largest T s⟩,
    rfl, sub_pos, ?_, ?_, fun _ _ => rfl, fun z => payoff0_singletonShift T (fun _ => z)⟩
  · rintro ⟨ω, s, hs⟩
    exact (congrArg abs (payoff0_of_mem T ω.property hs)).symm.trans_le (abs_payoff_le T s ω hs)
  · obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' (classes_nonempty T) (fun s =>
      (menusFor T.support s).sup' (menusFor_nonempty T.support s) fun ω => |payoff0 T ω.val s|)
    obtain ⟨ω, hw, he⟩ := Finset.exists_mem_eq_sup' (menusFor_nonempty T.support s)
      (fun ω => |payoff0 T ω.val s|)
    exact ⟨⟨ω, ⟨s, mem_menusFor.mp hw⟩⟩,
      (hs.trans he).trans (congrArg abs (payoff0_of_mem T ω.property (mem_menusFor.mp hw)))⟩

/-- A strict gap under a greedy profile orders the actual selection frequencies.
The lower class has the larger singleton share by at least the margin (D.16). -/
theorem strictGap (full : FullMonotone T) (two : 2 ≤ Fintype.card S) (hc : 0 < shareMargin T)
    {q : ChoiceProfile T.support} {v : Valuation S} (hg : Greedy T.support v q)
    {i j : S} (lt : v i < v j) :
    mass0 T {j} + selectionMass T q i ≤ selectionMass T q j ∧
    selectionMass T q i < selectionMass T q j ∧
    shareMargin T ≤ singletonShare T q i - singletonShare T q j ∧
    singletonShare T q j < singletonShare T q i := by
  have h := full.assumptions T two
  have gap := mass_gap_of_greedy_unequal T h full hg lt
  have bound := singleton_share_gap T h hc q gap
  exact ⟨gap, lt_of_lt_of_le (lt_add_of_pos_left _ ((mass0_pos_iff T _).mpr (h.singleton j))) gap,
    bound, sub_pos.mp (hc.trans_le bound)⟩

/-- Assumption 3.2 specializes the share gap to the square of the common mass. -/
theorem equalMassGap {m : ℝ} (full : MonotoneMenus T m) (two : 2 ≤ Fintype.card S)
    {q : ChoiceProfile T.support} {v : Valuation S} (hg : Greedy T.support v q)
    {i j : S} (lt : v i < v j) :
    shareMargin T = m^2 ∧ selectionMass T q i < selectionMass T q j ∧
    m^2 ≤ singletonShare T q i - singletonShare T q j ∧
    singletonShare T q j < singletonShare T q i := by
  have he := shareMargin_of_equal T full.mass
  have hc : 0 < shareMargin T := he.symm ▸ sq_pos_of_pos full.positive
  obtain ⟨_, hD, hb, hq⟩ := strictGap T (full.toFull T) two hc hg lt
  exact ⟨he, hD, he.symm.trans_le hb, hq⟩

/-- The gap condition contradicts the ordering of consistent shifted values
once z is strictly above the indifference threshold. Every VE is covered. -/
theorem nearIndifference (full : FullMonotone T) (two : 2 ≤ Fintype.card S)
    (hc : 0 < shareMargin T) {z : ℝ} (hz : 2 * magnitude T / shareMargin T < z)
    {v : Valuation S} {q : ChoiceProfile T.support} (ve : IsVE (shift T z) v q) :
    (∀ s, v s = baseMean T q s + singletonShare T q s * z) ∧ ∀ i j, v i = v j := by
  have h := full.assumptions T two
  have impossible (i j : S) (lt : v i < v j) : False :=
    lt.not_gt (reversed_of_unequal_gap T h hc hz ve (strictGap T full two hc ve.1 lt).1)
  exact ⟨shifted_value_unequal T h ve,
    fun i j => le_antisymm (le_of_not_gt (impossible j i)) (le_of_not_gt (impossible i j))⟩

/-- Use the selected path at the December threshold. A zero limiting entry
would imply a mass gap and hence contradict total indifference. -/
theorem nearSelection (full : FullMonotone T) (two : 2 ≤ Fintype.card S)
    (hc : 0 < shareMargin T) {z : ℝ} (hz : 2 * magnitude T / shareMargin T < z)
    (hd : highShiftCutoff T (full.assumptions T two) < z) :
    GroupConclusions T z := by
  have h := full.assumptions T two
  obtain ⟨path, v, q, hu, hv, hq, ve, _⟩ := highShift_selection T h hd
  refine ⟨fun _ _ hve => (nearIndifference T full two hc hz hve).2,
    path, v, q, fun β => (hu β).1, hv, hq, ve, ?_⟩
  intro ω i hi
  by_contra! hzero
  have hb : Tendsto (fun n : ℕ => (n : Sensitivity)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨j, gap⟩ := mass_gap_of_zero_limit T h full (hq.comp hb) ω i hi
    (le_antisymm hzero (q.nonneg ω i))
  exact ((nearIndifference T full two hc hz ve).2 j i).not_lt
    (reversed_of_unequal_gap T h hc hz ve gap)

/-- At the strict negative threshold retain the December definition of strict
VE and the simultaneous branches for all rankings, with no genericity premise. -/
theorem nearRankings (full : FullMonotone T) (two : 2 ≤ Fintype.card S)
    (hc : 0 < shareMargin T) {z : ℝ} (hz : z < -(2 * magnitude T / shareMargin T)) :
    (∀ r, Represents r (rankingValues T r z) ∧ rankingValues T r z ∈ veSet (shift T z) ∧
      MenuWiseStrict T.support (rankingValues T r z)) ∧
    RankingBranches (shift T z) (fun r => rankingValues T r z) := by
  obtain ⟨hr, hb⟩ := near_low_branches T full two hc hz
  refine ⟨fun r => ?_, hb⟩
  obtain ⟨rep, a, hstrict, hve, _⟩ := hr r
  exact ⟨rep, ⟨_, hve⟩, (menuWiseStrict_iff_exists_strictSelector _ _).mpr ⟨a, hstrict⟩⟩

/-- The alternative in line 894 conditions on a menu being contained in
each proper nonempty group. Its conclusion does not require full support,
equal singleton probabilities or monotonicity of masses. -/
theorem groupAlternative (h : Assumptions T)
    (hg : ∀ A : Finset S, A.Nonempty → A ≠ univ → singletonProbability T < groupRatio T A)
    {z : ℝ} (hz : groupCutoff T h < z) :
    (∀ v q, IsVE (shift T z) v q → ∀ i j, v i = v j) ∧
    (highShiftCutoff T h < z → GroupConclusions T z) := by
  have strict : StrictGroups T := fun A ha hn =>
    (lt_div_iff₀ (containedMass_pos T h ha)).mp (hg A ha hn)
  exact ⟨fun _ _ hve => group_indifference T h strict hve hz,
    fun hd => group_selection T h strict (max_lt hz hd)⟩

end CQL.Feedback
