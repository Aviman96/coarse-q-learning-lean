module

public import CQL.Equilibrium.Derivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Displaced payoffs and primitive corrective feedback

Appendix D, equation (D.9) and Proposition D.6, frozen PDF pp. 74–75.
All menu sums use the positive support of the reduced tree.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (s r : S)

/-- Supported menus containing both classes. -/
def pairMenus : Finset (Menu T.support) :=
  (menusFor T.support s).filter fun ω => r ∈ ω.val

@[simp] theorem mem_pairMenus {ω : Menu T.support} :
    ω ∈ pairMenus T s r ↔ s ∈ ω.val ∧ r ∈ ω.val := by
  simp [pairMenus]

/-- The expected rival share conditional on selection of the focal class. -/
def rivalExpectation : ℝ :=
  finiteExpectation (conditionalWeight T β v s) (fun ω => logit β v ω.val r)

/-- Covariance of focal payoffs with the rival share under the same conditional law. -/
def payoffCrowdingCovariance : ℝ :=
  finiteCovariance (conditionalWeight T β v s) (fun ω => payoff0 T ω.val s)
    (fun ω => logit β v ω.val r)

/-- The unnormalized displaced-menu weight in (D.9). -/
def displacedWeight (ω : Menu T.support) : ℝ :=
  T.parameters.mass ω / (logitDenom β v ω.val) ^ 2

def displacedDenominator : ℝ :=
  ∑ ω ∈ pairMenus T s r, displacedWeight T β v ω

/-- The displaced mean is used for co-occurring pairs, where its denominator is positive. -/
def displacedMean : ℝ :=
  (∑ ω ∈ pairMenus T s r, displacedWeight T β v ω * payoff0 T ω.val s) /
    displacedDenominator T β v s r

theorem displacedWeight_pos (ω : Menu T.support) : 0 < displacedWeight T β v ω :=
  div_pos (T.parameters.mass_pos ω) (pow_pos (denom_pos β v (T.support.menu_ne ω.val ω.property)) _)

theorem displacedDenominator_pos (h : (pairMenus T s r).Nonempty) :
    0 < displacedDenominator T β v s r :=
  Finset.sum_pos (fun ω _ => displacedWeight_pos T β v ω) h

/-- The common factor converting the primitive displaced weights to the conditional
expectation does not depend on the menu. The formula includes empty pair support. -/
theorem conditionalExpectation_mul_rival (f : Menu T.support → ℝ) :
    finiteExpectation (conditionalWeight T β v s) (fun ω => f ω * logit β v ω.val r) =
      (Real.exp (β * v s) * Real.exp (β * v r) / propensity T β v s) *
        ∑ ω ∈ pairMenus T s r, displacedWeight T β v ω * f ω := by
  rw [conditionalExpectation_eq_sum_menusFor, Finset.mul_sum]
  calc
    _ = ∑ ω ∈ pairMenus T s r, conditionalWeight T β v s ω * (f ω * logit β v ω.val r) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro ω hs hpair
      have hr : r ∉ ω.val := fun hr => hpair ((mem_pairMenus T s r).2 ⟨mem_menusFor.mp hs, hr⟩)
      simp [hr]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro ω hω
      obtain ⟨hs, hr⟩ := (mem_pairMenus T s r).1 hω
      rw [conditionalWeight, logit_of_mem β v hs, logit_of_mem β v hr, displacedWeight]
      field_simp

theorem rivalExpectation_eq_displacedDenominator :
    rivalExpectation T β v s r =
      (Real.exp (β * v s) * Real.exp (β * v r) / propensity T β v s) *
        displacedDenominator T β v s r := by
  simpa only [rivalExpectation, one_mul, mul_one, displacedDenominator] using
    conditionalExpectation_mul_rival T β v s r (fun _ => 1)

theorem rivalExpectation_pos (h : (pairMenus T s r).Nonempty) :
    0 < rivalExpectation T β v s r := by
  rw [rivalExpectation_eq_displacedDenominator]
  exact mul_pos (div_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (propensity_pos T β v s))
    (displacedDenominator_pos T β v s r h)

/-- Equation (D.9), including zero sensitivity. -/
theorem payoffCrowdingCovariance_eq (h : (pairMenus T s r).Nonempty) :
    payoffCrowdingCovariance T β v s r =
      rivalExpectation T β v s r * (displacedMean T β v s r - assessment T β v s) := by
  change finiteExpectation (conditionalWeight T β v s) (fun ω => payoff0 T ω.val s * logit β v ω.val r) -
    finiteExpectation (conditionalWeight T β v s) (fun ω => payoff0 T ω.val s) * rivalExpectation T β v s r = _
  rw [conditionalExpectation_mul_rival, conditionalExpectation_payoff,
    rivalExpectation_eq_displacedDenominator, displacedMean]
  field_simp [(displacedDenominator_pos T β v s r h).ne']

theorem payoffCrowdingCovariance_nonpos_iff (h : (pairMenus T s r).Nonempty) :
    payoffCrowdingCovariance T β v s r ≤ 0 ↔ displacedMean T β v s r ≤ assessment T β v s := by
  rw [payoffCrowdingCovariance_eq T β v s r h, ← sub_nonpos (a := displacedMean T β v s r)]
  exact ⟨fun hn => nonpos_of_mul_nonpos_right hn (rivalExpectation_pos T β v s r h),
    fun hn => mul_nonpos_of_nonneg_of_nonpos (rivalExpectation_pos T β v s r h).le hn⟩

/-- When the two classes never meet, both rival-weighted expectations vanish. -/
theorem payoffCrowdingCovariance_of_not_cooccurring (h : ¬ (pairMenus T s r).Nonempty) :
    payoffCrowdingCovariance T β v s r = 0 := by
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  change finiteExpectation (conditionalWeight T β v s) (fun ω => payoff0 T ω.val s * logit β v ω.val r) -
    finiteExpectation (conditionalWeight T β v s) (fun ω => payoff0 T ω.val s) * rivalExpectation T β v s r = _
  rw [conditionalExpectation_mul_rival, rivalExpectation_eq_displacedDenominator]
  simp [displacedDenominator, he]

/-- Ex ante probability of the proper supermenus of the pair. -/
def higherPairMass : ℝ :=
  ∑ ω ∈ (pairMenus T s r).filter (fun ω => ({s, r} : Finset S) ⊂ ω.val), T.parameters.mass ω

/-- Left-hand side of (D.10). The minimum covers every supported focal menu. -/
def primitiveLowerBound : ℝ :=
  payoffMin T s + mass0 T {s} / availability T s * (payoff0 T {s} s - payoffMin T s)

/-- Right-hand side of (D.10). The maximum includes the binary menu. -/
def primitiveUpperBound (h : (pairMenus T s r).Nonempty) : ℝ :=
  let p := mass0 T {s, r}
  let H := higherPairMass T s r
  let U := (pairMenus T s r).sup' h (fun ω => payoff0 T ω.val s)
  (p * payoff0 T {s, r} s + H * U) / (p + H)

theorem singletonMass_le_propensity (hs : {s} ∈ T.support.menus) :
    mass0 T {s} ≤ propensity T β v s := by
  let b : Menu T.support := ⟨{s}, hs⟩
  have hb : b ∈ menusFor T.support s := mem_menusFor.mpr (Finset.mem_singleton_self s)
  have hc := Finset.single_le_sum (f := fun ω : Menu T.support =>
    T.parameters.mass ω * logit β v ω.val s)
    (fun ω _ => mul_nonneg (T.parameters.mass_pos ω).le (logit_nonneg β v ω.val s)) hb
  simpa [b, hs, propensity, selectionMass, logitProfile] using hc

/-- The selected singleton's excess above the minimum contributes its full conditional share. -/
theorem singleton_excess_le_assessment (hs : {s} ∈ T.support.menus) :
    payoffMin T s + mass0 T {s} / propensity T β v s * (payoff0 T {s} s - payoffMin T s) ≤
      assessment T β v s := by
  let b : Menu T.support := ⟨{s}, hs⟩
  have hb : b ∈ menusFor T.support s := mem_menusFor.mpr (Finset.mem_singleton_self s)
  have h := Finset.single_le_sum
    (f := fun ω : Menu T.support => conditionalWeight T β v s ω * (payoff0 T ω.val s - payoffMin T s))
    (fun ω hω => mul_nonneg ((conditionalWeight_pos_iff T β v s ω).2 (mem_menusFor.mp hω)).le
      (sub_nonneg.mpr (payoffMin_le T s hω))) hb
  have hw : conditionalWeight T β v s b = mass0 T {s} / propensity T β v s := by
    simp [conditionalWeight, b, hs]
  simp only [hw, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_conditionalWeight,
    one_mul, ← assessment_eq_weightedSum] at h
  change _ ≤ _ - _ at h
  change payoffMin T s + _ ≤ _
  dsimp only [b] at h
  linarith

theorem primitiveLowerBound_le_assessment (hs : {s} ∈ T.support.menus) :
    primitiveLowerBound T s ≤ assessment T β v s := by
  have hm := payoffMin_le T s (ω := ⟨{s}, hs⟩) (mem_menusFor.mpr (Finset.mem_singleton_self s))
  unfold primitiveLowerBound
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hm)))
    (singleton_excess_le_assessment T β v s hs)
  exact div_le_div_of_nonneg_left ((mass0_pos_iff T _).2 hs).le (propensity_pos T β v s)
    (propensity_le_availability T β v s)

private theorem pair_subset {ω : Menu T.support} (hω : ω ∈ pairMenus T s r) :
    ({s, r} : Finset S) ⊆ ω.val := by
  obtain ⟨hs, hr⟩ := (mem_pairMenus T s r).mp hω
  exact Finset.insert_subset_iff.mpr ⟨hs, Finset.singleton_subset_iff.mpr hr⟩

theorem sum_mass_pairMenus (hb : {s, r} ∈ T.support.menus) :
    ∑ ω ∈ pairMenus T s r, T.parameters.mass ω = mass0 T {s,r} + higherPairMass T s r := by
  let b : Menu T.support := ⟨{s,r}, hb⟩
  have hmem : b ∈ pairMenus T s r := by simp [b]
  have herase : (pairMenus T s r).filter (fun ω => ({s,r} : Finset S) ⊂ ω.val) =
      (pairMenus T s r).erase b := by
    ext ω
    rw [Finset.mem_filter, Finset.mem_erase, Finset.ssubset_iff_subset_ne]
    constructor
    · exact fun ⟨hω, _, hne⟩ => ⟨fun he => hne (congrArg Subtype.val he.symm), hω⟩
    · exact fun ⟨hne, hω⟩ => ⟨hω, pair_subset T s r hω, fun he => hne (Subtype.ext he.symm)⟩
  rw [higherPairMass, herase, mass0_of_mem T hb, add_comm]
  exact (Finset.sum_erase_add _ _ hmem).symm

theorem pairMass_pos (hb : {s, r} ∈ T.support.menus) :
    0 < mass0 T {s,r} + higherPairMass T s r := by
  exact add_pos_of_pos_of_nonneg ((mass0_pos_iff T _).2 hb)
    (Finset.sum_nonneg fun ω _ => (T.parameters.mass_pos ω).le)

/-- Binary menus have the smallest logit denominator among common menus. -/
theorem binary_displacedShare_ge (hb : {s, r} ∈ T.support.menus) :
    mass0 T {s,r} / (mass0 T {s,r} + higherPairMass T s r) ≤
      displacedWeight T β v ⟨{s,r}, hb⟩ / displacedDenominator T β v s r := by
  let b : Menu T.support := ⟨{s,r}, hb⟩
  have hmem : b ∈ pairMenus T s r := by simp [b]
  have hD := displacedDenominator_pos T β v s r ⟨b, hmem⟩
  have hz : 0 < logitDenom β v ({s,r} : Finset S) := denom_pos β v (Finset.insert_nonempty _ _)
  have hsum : displacedDenominator T β v s r ≤
      (mass0 T {s,r} + higherPairMass T s r) / (logitDenom β v {s,r}) ^ 2 := by
    rw [← sum_mass_pairMenus T s r hb, Finset.sum_div]
    apply Finset.sum_le_sum
    intro ω hω
    have hzle : logitDenom β v {s,r} ≤ logitDenom β v ω.val :=
      Finset.sum_le_sum_of_subset_of_nonneg (pair_subset T s r hω) (fun j _ _ => (Real.exp_pos _).le)
    exact div_le_div_of_nonneg_left (T.parameters.mass_pos ω).le (sq_pos_of_pos hz)
      (pow_le_pow_left₀ hz.le hzle 2)
  apply (div_le_div_iff₀ (pairMass_pos T s r hb) hD).2
  calc
    _ ≤ mass0 T {s,r} * ((mass0 T {s,r} + higherPairMass T s r) / (logitDenom β v {s,r}) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum ((mass0_pos_iff T _).2 hb).le
    _ = _ := by rw [displacedWeight, mass0_of_mem T hb]; ring

/-- The displaced mean is bounded by the binary payoff and the maximum over common menus. -/
theorem displacedMean_le_primitiveUpperBound (h : (pairMenus T s r).Nonempty)
    (hb : {s, r} ∈ T.support.menus) :
    displacedMean T β v s r ≤ primitiveUpperBound T s r h := by
  let b : Menu T.support := ⟨{s,r}, hb⟩
  let U := (pairMenus T s r).sup' h (fun ω => payoff0 T ω.val s)
  have hmem : b ∈ pairMenus T s r := by simp [b]
  have hmax {ω : Menu T.support} (hω : ω ∈ pairMenus T s r) : payoff0 T ω.val s ≤ U :=
    Finset.le_sup' (fun ν : Menu T.support => payoff0 T ν.val s) hω
  have hD := displacedDenominator_pos T β v s r h
  have hgap : mass0 T {s,r} / (mass0 T {s,r} + higherPairMass T s r) *
      (U - payoff0 T {s,r} s) ≤ U - displacedMean T β v s r := calc
    _ ≤ displacedWeight T β v b / displacedDenominator T β v s r * (U - payoff0 T b.val s) :=
      mul_le_mul_of_nonneg_right (binary_displacedShare_ge T β v s r hb)
        (sub_nonneg.mpr (hmax hmem))
    _ = displacedWeight T β v b * (U - payoff0 T b.val s) / displacedDenominator T β v s r :=
      div_mul_eq_mul_div _ _ _
    _ ≤ (∑ ω ∈ pairMenus T s r, displacedWeight T β v ω * (U - payoff0 T ω.val s)) /
        displacedDenominator T β v s r :=
      div_le_div_of_nonneg_right (Finset.single_le_sum (fun ω hω =>
        mul_nonneg (displacedWeight_pos T β v ω).le (sub_nonneg.mpr (hmax hω))) hmem) hD.le
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, displacedMean]
      rw [← displacedDenominator]
      field_simp [hD.ne']
  change _ ≤ (mass0 T {s,r} * payoff0 T {s,r} s + higherPairMass T s r * U) /
    (mass0 T {s,r} + higherPairMass T s r)
  calc
    _ ≤ U - mass0 T {s,r} / (mass0 T {s,r} + higherPairMass T s r) *
        (U - payoff0 T {s,r} s) := by linarith
    _ = _ := by
      have hn := (pairMass_pos T s r hb).ne'
      generalize mass0 T {s,r} = p, higherPairMass T s r = H at hn ⊢
      field_simp [hn]
      ring

/-- Proposition D.6. Condition (D.10) is imposed only on distinct co-occurring ordered
pairs. The conclusion covers all distinct rivals, ambient valuations and finite sensitivities. -/
theorem payoffCrowdingCovariance_nonpos_of_primitive_bounds
    (hs : ∀ i : S, {i} ∈ T.support.menus)
    (hb : ∀ i j : S, i ≠ j → (pairMenus T i j).Nonempty → {i,j} ∈ T.support.menus)
    (hbound : ∀ i j : S, i ≠ j → ∀ h : (pairMenus T i j).Nonempty,
      primitiveUpperBound T i j h ≤ primitiveLowerBound T i)
    (hne : s ≠ r) : payoffCrowdingCovariance T β v s r ≤ 0 := by
  by_cases h : (pairMenus T s r).Nonempty
  · exact (payoffCrowdingCovariance_nonpos_iff T β v s r h).2
      ((displacedMean_le_primitiveUpperBound T β v s r h (hb s r hne h)).trans
        ((hbound s r hne h).trans (primitiveLowerBound_le_assessment T β v s (hs s))))
  · exact (payoffCrowdingCovariance_of_not_cooccurring T β v s r h).le

end CQL
