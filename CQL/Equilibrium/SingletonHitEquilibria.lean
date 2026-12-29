module

public import CQL.Equilibrium.SingletonHitSelector
public import CQL.Equilibrium.GroupThreshold

/-! December D.9. The unshifted range and the product of the two minimum
masses give the strict cutoff, independently of any payoff genericity. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Finset
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem payoffRange_nonneg : 0 ≤ payoffRange T := by
  obtain ⟨i,_⟩ := classes_nonempty T
  obtain ⟨ω,hω⟩ := menusFor_nonempty T.support i
  have hi := mem_menusFor.mp hω
  exact sub_nonneg.mpr ((minimum_le_payoff T i ω hi).trans (payoff_le_maximum T i ω hi))

theorem baseMean_range (h : Assumptions T) (q : ChoiceProfile T.support) (i : S) :
    minimumPayoff T ≤ baseMean T q i ∧ baseMean T q i ≤ maximumPayoff T := by
  have bounds := unshifted_sum_bounds T q {i}
  simp only [groupSelection,sum_singleton] at bounds
  have pos := selection_pos_of_singletons T h.singleton q i
  exact ⟨(le_div_iff₀ pos).mpr ((mul_comm _ _).trans_le bounds.1),
    (div_le_iff₀ pos).mpr (bounds.2.trans_eq (mul_comm _ _))⟩

/-- The gap estimate is quantitative also at the cutoff, where strict
preference is not asserted. -/
theorem selector_value_gap (h : Assumptions T) (a : Selector T.support) {z : ℝ} (hz : z ≤ 0)
    {i j : S} (gap : hittingGap T h ≤
      singletonShare T (pureProfile a) j - singletonShare T (pureProfile a) i) :
    |z| * hittingGap T h - payoffRange T ≤ selectorValues T a z i - selectorValues T a z j := by
  rw [abs_of_nonpos hz]
  unfold selectorValues payoffRange
  linarith only [mul_le_mul_of_nonneg_left gap (neg_nonneg.mpr hz),
    (baseMean_range T h (pureProfile a) i).1,(baseMean_range T h (pureProfile a) j).2]

theorem low_shift_negative (h : Assumptions T) {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    z < 0 :=
  hz.trans_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (payoffRange_nonneg T)) (hittingGap_pos T h).le)

theorem strict_of_share_gap (h : Assumptions T) (a : Selector T.support) {z : ℝ}
    (hz : z < -payoffRange T / hittingGap T h) {i j : S}
    (gap : hittingGap T h ≤ singletonShare T (pureProfile a) j - singletonShare T (pureProfile a) i) :
    selectorValues T a z j < selectorValues T a z i := by
  have neg := (low_shift_negative T h hz).le
  have he := selector_value_gap T h a neg gap
  rw [abs_of_nonpos neg] at he
  linarith only [he,(lt_div_iff₀ (hittingGap_pos T h)).mp hz]

theorem hit_selector_ve (h : Assumptions T) {a : Selector T.support} {H : Finset S}
    (ha : HitSelector T h H a) {z : ℝ} (hz : z < -payoffRange T / hittingGap T h) :
    IsStrictSelector T.support (selectorValues T a z) a ∧
    IsVE (shift T z) (selectorValues T a z) (pureProfile a) ∧
    MenuWiseStrict T.support (selectorValues T a z) ∧
    ∀ i ∈ H, ∀ j ∉ H, selectorValues T a z j < selectorValues T a z i := by
  have hs : IsStrictSelector T.support (selectorValues T a z) a := fun ω j hj ne =>
    strict_of_share_gap T h a hz (ha.within ω j hj ne)
  exact ⟨hs,⟨(hs.greedy_iff _).mpr rfl,selectorValues_balance T h.singleton a z⟩,
    (menuWiseStrict_iff_exists_strictSelector _ _).mpr ⟨a,hs⟩,
    fun i hi j hj => strict_of_share_gap T h a hz (ha.across i hi j hj)⟩

theorem distinct_strict_selectors {H K : Finset S} (h : Assumptions T)
    {a b : Selector T.support} (ha : HitSelector T h H a) (hb : HitSelector T h K b)
    {v : Valuation S} (sa : IsStrictSelector T.support v a) (sb : IsStrictSelector T.support v b) :
    H = K := by
  by_contra ne
  obtain ⟨ω,_,hne⟩ := hit_selectors_distinct T h ha hb ne
  exact hne ((sb.maximizes_iff ω _).mp ((sa.maximizes_iff ω _).mpr rfl))

/-- All hitting sets at once. The same family of selectors works for every
shift below the explicit cutoff. -/
theorem hitting_equilibria (h : Assumptions T) :
    2 ≤ (hittingFamily T).card ∧
    ∃ a : ↥(hittingFamily T) → Selector T.support,
      (∀ H, HitSelector T h H.val (a H)) ∧ ∀ z < -payoffRange T / hittingGap T h,
      Function.Injective (fun H => selectorValues T (a H) z) ∧
      ∀ H, IsStrictSelector T.support (selectorValues T (a H) z) (a H) ∧
        IsVE (shift T z) (selectorValues T (a H) z) (pureProfile (a H)) ∧
        MenuWiseStrict T.support (selectorValues T (a H) z) ∧
        ∀ i ∈ H.val, ∀ j ∉ H.val, selectorValues T (a H) z j < selectorValues T (a H) z i := by
  choose a ha using (fun H : ↥(hittingFamily T) =>
    hit_selector_exists T h ((mem_hittingFamily T).mp H.property))
  refine ⟨two_le_hittingFamily T h,a,ha,fun z hz => ⟨?_,fun H => hit_selector_ve T h (ha H) hz⟩⟩
  intro H K eq
  have sa := (hit_selector_ve T h (ha H) hz).1
  have sb := (hit_selector_ve T h (ha K) hz).1
  change selectorValues T (a H) z = selectorValues T (a K) z at eq
  rw [eq] at sa
  exact Subtype.ext (distinct_strict_selectors T h (ha H) (ha K) sa sb)

end CQL.HighSingleton
