module

public import CQL.Equilibrium.HighSingletonThreshold
public import CQL.Equilibrium.HighSensitivity

/-! The static contradiction behind D.4 and Main Theorem 5. Even a tied VE
cannot use a pure profile obtainable from a common strict score ranking. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def singletonRow (h : Assumptions T) (s : S) : Menu T.support := ⟨{s},h.singleton s⟩

theorem single_probability (h : Assumptions T) (q : ChoiceProfile T.support) (s : S) :
    q.val (singletonRow T h s) s = 1 := by simpa [singletonRow] using q.sum_row (singletonRow T h s)

private theorem alone_value (h : Assumptions T) {z : ℝ} {v : Valuation S} {q : ChoiceProfile T.support}
    (hv : IsVE (shift T z) v q) (s : S)
    (alone : ∀ ω : Menu T.support, ω.val ≠ {s} → q.val ω s = 0) : v s = anchor T s + z := by
  let row := singletonRow T h s
  have isolate (f : Menu T.support → ℝ) :
      ∑ ν, T.parameters.mass ν*q.val ν s*f ν = mass0 T {s}*f row := by
    rw [sum_eq_single row, single_probability T h q, mul_one, mass0_of_mem T (h.singleton s)]
    · rfl
    · intro ν _ hne
      rw [alone ν (fun he => hne (Subtype.ext he)), mul_zero, zero_mul]
    · simp
  have sel : selectionMass T q s = mass0 T {s} := by
    rw [selectionMass_eq_sum_univ]
    simpa only [mul_one] using isolate (fun _ => 1)
  have pay : profileRewardMass T q s = mass0 T {s} * anchor T s := by
    rw [profileRewardMass_eq_sum_univ]
    exact isolate (fun ν => payoff0 T ν.val s)
  have bal := hv.2 s
  rw [profileRewardMass_singletonShift] at bal
  change v s * selectionMass T q s = profileRewardMass T q s + mass0 T {s}*z at bal
  rw [sel, pay] at bal
  apply mul_right_cancel₀ ((mass0_pos_iff T _).2 (h.singleton s)).ne'
  linarith only [bal]

theorem rewardMass_le_global (q : ChoiceProfile T.support) (s : S) :
    profileRewardMass T q s ≤ selectionMass T q s * maximumPayoff T := by
  rw [profileRewardMass, selectionMass, Finset.sum_mul]
  exact sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (payoff_le_maximum T s ω (mem_menusFor.mp hω))
    (mul_nonneg (T.parameters.mass_pos ω).le (q.nonneg ω s))

private theorem winner_mass (h : Assumptions T) (q : ChoiceProfile T.support) (s : S)
    (ω : Menu T.support) (hc : 2 ≤ ω.val.card) (win : q.val ω s = 1) :
    mass0 T {s} + leastCompetitiveMass T h ≤ selectionMass T q s := by
  let row := singletonRow T h s
  have hne : row ≠ ω := by
    rintro rfl
    change 2 ≤ ({s} : Finset S).card at hc
    simp at hc
  let f := fun ν : Menu T.support => T.parameters.mass ν * q.val ν s
  have sub : ∑ ν ∈ ({row,ω} : Finset _), f ν ≤ ∑ ν, f ν :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ν _ _ => mul_nonneg (T.parameters.mass_pos ν).le (q.nonneg ν s)
  rw [sum_pair hne] at sub
  change T.parameters.mass row*q.val row s + T.parameters.mass ω*q.val ω s ≤ _ at sub
  rw [single_probability T h q s, win, mul_one, mul_one] at sub
  rw [selectionMass_eq_sum_univ, mass0_of_mem T (h.singleton s)]
  change T.parameters.mass row + leastCompetitiveMass T h ≤ ∑ ν, f ν
  linarith only [sub, leastCompetitiveMass_le T h ω hc]

private theorem winner_value (h : Assumptions T) {z : ℝ} (hz : 0 ≤ z)
    {v : Valuation S} {q : ChoiceProfile T.support} (hv : IsVE (shift T z) v q) (s : S)
    (ω : Menu T.support) (hc : 2 ≤ ω.val.card) (win : q.val ω s = 1) :
    v s ≤ maximumPayoff T + lambdaStar T h*z := by
  let D := selectionMass T q s
  have mass := winner_mass T h q s ω hc win
  have hD : 0 < D := (add_pos ((mass0_pos_iff T _).2 (h.singleton s)) (leastCompetitiveMass_pos T h)).trans_le mass
  have bal := hv.2 s
  rw [profileRewardMass_singletonShift] at bal
  change v s * D = profileRewardMass T q s + mass0 T {s}*z at bal
  have base : profileRewardMass T q s / D ≤ maximumPayoff T := by
    apply (div_le_iff₀ hD).2
    simpa only [mul_comm (maximumPayoff T)] using rewardMass_le_global T q s
  have he : v s = profileRewardMass T q s / D + (mass0 T {s}/D)*z := by
    rw [(eq_div_iff hD.ne').2 bal]
    ring
  exact he.le.trans (add_le_add base (mul_le_mul_of_nonneg_right (fraction_le_lambdaStar T h s mass) hz))

/-- The excluded pure profile may be implemented by a different valuation vector.
This extra quantifier is needed for limits whose valuation vector itself has ties. -/
theorem not_implementable_pure (h : Assumptions T) {z : ℝ} (hz : 0 ≤ z) (htie : tieCutoff T h < z)
    {u v : Valuation S} {a : Selector T.support} (strict : IsStrictSelector T.support u a) :
    ¬ IsVE (shift T z) v (pureProfile a) := by
  intro hv
  obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image u (classes_nonempty T)
  have alone (ν : Menu T.support) (hns : ν.val ≠ {i}) : (pureProfile a).val ν i = 0 := by
    apply ite_eq_right
    intro hi
    have hcomp := competitive_of_ne_singleton T (s := i) (ω := ν) (hi.symm ▸ (a ν).property) hns
    obtain ⟨t,ht,htne⟩ := exists_mem_ne ((mem_competitive T).mp hcomp).2 i
    have lt := strict ν t ht (hi ▸ htne)
    rw [← hi] at lt
    exact (hmin t (mem_univ t)).not_gt lt
  have vi := alone_value T h hv i alone
  obtain ⟨ω,hω⟩ := competitive_nonempty T h i
  obtain ⟨hi,hc⟩ := (mem_competitive T).mp hω
  let j := (a ω).val
  have win : (pureProfile a).val ω j = 1 := by simp [j]
  have order := (hv.1 ω j (by rw [win]; norm_num)).2 i hi
  have upper := winner_value T h hz hv j ω hc win
  rw [vi] at order
  linarith only [order, upper, leastAnchor_le T i, cutoff_gap T h htie]

theorem no_menuWiseStrict (h : Assumptions T) {z : ℝ} (hz : cutoff T h < z)
    {v : Valuation S} {q : ChoiceProfile T.support} (hv : IsVE (shift T z) v q) : ¬ MenuWiseStrict T.support v := by
  intro hs
  obtain ⟨a,ha⟩ := (menuWiseStrict_iff_exists_strictSelector T.support v).mp hs
  obtain rfl := (ha.greedy_iff q).mp hv.1
  exact not_implementable_pure T h ((cutoff_nonnegative T h).trans hz.le) ((tieCutoff_le_cutoff T h).trans_lt hz) ha hv

end CQL.HighSingleton
