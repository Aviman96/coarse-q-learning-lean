module

public import CQL.Equilibrium.GroupMass
import Mathlib.Tactic.Linarith

/-!
# The explicit payoff-range threshold in D.5

The minimum is over nonempty groups. The denominator is the least
strictly positive excess of the singleton fraction over its minimum.
-/

@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def groups (S : Type*) [Fintype S] [DecidableEq S] : Finset (Finset S) :=
  univ.filter Finset.Nonempty

@[simp] theorem mem_groups (A : Finset S) : A ∈ groups S ↔ A.Nonempty := by
  simp [groups]

include T in
theorem groups_nonempty : (groups S).Nonempty :=
  ⟨univ, (mem_groups _).mpr (classes_nonempty T)⟩

def minimumRatio : ℝ := (groups S).inf' (groups_nonempty T) (groupRatio T)

theorem minimumRatio_le {A : Finset S} (ha : A.Nonempty) : minimumRatio T ≤ groupRatio T A :=
  inf'_le _ ((mem_groups _).mpr ha)

def largerGroups : Finset (Finset S) := (groups S).filter fun A => minimumRatio T < groupRatio T A

theorem largerGroups_nonempty (h : Assumptions T) : (largerGroups T).Nonempty := by
  obtain ⟨s⟩ := T.support.nonempty_class
  refine ⟨{s}, mem_filter.mpr ⟨(mem_groups _).mpr (singleton_nonempty s), ?_⟩⟩
  have hm := minimumRatio_le T (classes_nonempty T)
  rw [groupRatio_univ] at hm
  rw [groupRatio_singleton T h]
  exact hm.trans_lt (singletonProbability_range T h).2

def ratioGap (h : Assumptions T) : ℝ :=
  (largerGroups T).inf' (largerGroups_nonempty T h) (fun A => groupRatio T A - minimumRatio T)

theorem ratioGap_pos (h : Assumptions T) : 0 < ratioGap T h :=
  (lt_inf'_iff (largerGroups_nonempty T h)).mpr fun _ ha =>
    sub_pos.mpr (mem_filter.mp ha).2

theorem ratioGap_le (h : Assumptions T) {A : Finset S} (ha : A.Nonempty)
    (hlt : minimumRatio T < groupRatio T A) : ratioGap T h ≤ groupRatio T A - minimumRatio T :=
  inf'_le (s := largerGroups T) (fun B => groupRatio T B - minimumRatio T)
    (mem_filter.mpr ⟨(mem_groups _).mpr ha, hlt⟩)

def minimumPayoff : ℝ := univ.inf' (classes_nonempty T) (payoffMin T)
def payoffRange : ℝ := maximumPayoff T - minimumPayoff T
def groupCutoff (h : Assumptions T) : ℝ := payoffRange T / ratioGap T h

theorem minimum_le_payoff (i : S) (ω : Menu T.support) (hi : i ∈ ω.val) :
    minimumPayoff T ≤ payoff0 T ω.val i :=
  (inf'_le (payoffMin T) (mem_univ i)).trans (payoffMin_le T i (mem_menusFor.mpr hi))

theorem groupCutoff_nonneg (h : Assumptions T) : 0 ≤ groupCutoff T h := by
  obtain ⟨s⟩ := T.support.nonempty_class
  obtain ⟨ω, hm⟩ := menusFor_nonempty T.support s
  have hs := mem_menusFor.mp hm
  exact div_nonneg (sub_nonneg.mpr ((minimum_le_payoff T s ω hs).trans
    (payoff_le_maximum T s ω hs))) (ratioGap_pos T h).le

variable {v : Valuation S} {q : ChoiceProfile T.support} {z : ℝ}

theorem shifted_value_sum (hv : IsVE (shift T z) v q) (A : Finset S) :
    ∑ i ∈ A, selectionMass T q i * v i =
      (∑ i ∈ A, profileRewardMass T q i) + z * groupSingleton T A := by
  rw [groupSingleton, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm, mul_comm z]
  have h := hv.2 i
  rw [profileRewardMass_singletonShift] at h
  exact h

theorem unshifted_sum_bounds (q : ChoiceProfile T.support) (A : Finset S) :
    groupSelection T q A * minimumPayoff T ≤ ∑ i ∈ A, profileRewardMass T q i ∧
    ∑ i ∈ A, profileRewardMass T q i ≤ groupSelection T q A * maximumPayoff T := by
  simp only [groupSelection, selectionMass, profileRewardMass, sum_mul]
  constructor
  · exact sum_le_sum fun i _ => sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
      (minimum_le_payoff T i ω (mem_menusFor.mp hω))
      (mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω i))
  · exact sum_le_sum fun i _ => sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
      (payoff_le_maximum T i ω (mem_menusFor.mp hω))
      (mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω i))

/-- The upper inequality in (D.10), with no support assumption on the VE profile. -/
theorem group_upper (h : Assumptions T) (hv : IsVE (shift T z) v q)
    (hz : 0 ≤ z) (m : ℝ) (hm : ∀ i, m ≤ v i) {A : Finset S} (ha : A.Nonempty) :
    m ≤ maximumPayoff T + z * groupRatio T A := by
  have hc := containedMass_pos T h ha
  have hle := containedMass_le_selection T q A
  have hd := hc.trans_le hle
  have hineq : groupSelection T q A * m ≤ ∑ i ∈ A, selectionMass T q i * v i := by
    rw [groupSelection, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (selectionMass_nonneg T q i)
  rw [shifted_value_sum T hv] at hineq
  have bound : m - maximumPayoff T ≤ z * groupSingleton T A / groupSelection T q A := by
    rw [le_div_iff₀ hd]
    linarith only [hineq, (unshifted_sum_bounds T q A).2]
  rw [groupRatio, ← mul_div_assoc, ← sub_le_iff_le_add']
  exact bound.trans (div_le_div_of_nonneg_left
    (mul_nonneg hz (groupSingleton_pos T h ha).le) hc hle)

/-- The lower inequality applies equally to the entire minimum level and to
any nonempty part which gets no mass from menus crossing its boundary. -/
theorem group_lower (h : Assumptions T) (hv : IsVE (shift T z) v q)
    (m : ℝ) {B : Finset S} (hb : B.Nonempty)
    (he : ∀ i ∈ B, v i = m) (hm : containedMass T B = groupSelection T q B) :
    minimumPayoff T + z * groupRatio T B ≤ m := by
  have hineq : ∑ i ∈ B, selectionMass T q i * v i = groupSelection T q B * m := by
    rw [groupSelection, sum_mul]
    exact sum_congr rfl fun i hi => by rw [he i hi]
  rw [shifted_value_sum T hv] at hineq
  rw [groupRatio, ← mul_div_assoc, ← le_sub_iff_add_le', div_le_iff₀ (containedMass_pos T h hb), hm]
  linarith only [hineq, (unshifted_sum_bounds T q B).1]

theorem minimizing_of_group_bounds (h : Assumptions T) (hv : IsVE (shift T z) v q)
    (hz : groupCutoff T h < z) {B : Finset S} (hb : B.Nonempty) (m : ℝ)
    (hm : ∀ i, m ≤ v i) (he : ∀ i ∈ B, v i = m)
    (hc : containedMass T B = groupSelection T q B) : groupRatio T B = minimumRatio T := by
  have hpos := (groupCutoff_nonneg T h).trans_lt hz
  obtain ⟨A, hA, hmin⟩ := Finset.exists_mem_eq_inf' (groups_nonempty T) (groupRatio T)
  have hlo := group_lower T h hv m hb he hc
  have hhi := group_upper T h hv hpos.le m hm ((mem_groups _).mp hA)
  change minimumRatio T = groupRatio T A at hmin
  rw [← hmin] at hhi
  apply le_antisymm _ (minimumRatio_le T hb)
  by_contra! hlt
  have gap := mul_le_mul_of_nonneg_left (ratioGap_le T h hb hlt) hpos.le
  have hc' := (div_lt_iff₀ (ratioGap_pos T h)).mp hz
  unfold payoffRange at hc'
  linarith only [hlo, hhi, gap, hc']

def lowest (v : Valuation S) : Finset S :=
  univ.filter fun i => ∀ j, v i ≤ v j

include T in
theorem lowest_nonempty (v : Valuation S) : (lowest v).Nonempty := by
  obtain ⟨i, _, hi⟩ := univ.exists_min_image v (classes_nonempty T)
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, fun j => hi j (mem_univ _)⟩⟩

theorem lowest_minimizes (h : Assumptions T) (hv : IsVE (shift T z) v q)
    (hz : groupCutoff T h < z) : groupRatio T (lowest v) = minimumRatio T := by
  obtain ⟨i, hi⟩ := lowest_nonempty T v
  have hm := (mem_filter.mp hi).2
  refine minimizing_of_group_bounds T h hv hz ⟨i, hi⟩ (v i) hm
    (fun s hs => le_antisymm ((mem_filter.mp hs).2 i) (hm s)) ?_
  apply containedMass_eq_selection
  intro ω s hs hp j hj
  exact mem_filter.mpr ⟨mem_univ _, fun k => ((hv.1 ω s hp).2 j hj).trans ((mem_filter.mp hs).2 k)⟩

theorem univ_of_minimizing (strict : StrictGroups T) (h : Assumptions T) {A : Finset S}
    (ha : A.Nonempty) (he : groupRatio T A = minimumRatio T) : A = univ := by
  by_contra hn
  have hlt : singletonProbability T < groupRatio T A :=
    (lt_div_iff₀ (containedMass_pos T h ha)).mpr (strict A ha hn)
  have hle := minimumRatio_le T (classes_nonempty T)
  rw [groupRatio_univ, ← he] at hle
  exact hlt.not_ge hle

theorem group_indifference (h : Assumptions T) (strict : StrictGroups T)
    (hv : IsVE (shift T z) v q) (hz : groupCutoff T h < z) : ∀ i j, v i = v j := by
  have hu := univ_of_minimizing T strict h (lowest_nonempty T v) (lowest_minimizes T h hv hz)
  have least (i : S) : ∀ j, v i ≤ v j := (mem_filter.mp (show i ∈ lowest v by rw [hu]; simp)).2
  exact fun i j => le_antisymm (least i j) (least j i)

end CQL.HighSingleton
