module

public import CQL.Core.ChoiceProfile
public import CQL.Core.Logit
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Order.LeftRight

import Mathlib.Tactic.Linarith

/-!
# Selection frequencies and conditional assessments

Appendix A, lines 108–121, and Appendix B, equations (B.1)–(B.2),
lines 700–716 (PDF pp. 48, 55).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem logit_feasible (H : MenuSupport S) (β : Sensitivity) (v : Valuation S) :
    Feasible (H := H) (fun ω s => logit β v ω.val s) := by
  intro ω
  exact ⟨logit_nonneg β v ω.val, fun _ hs => logit_of_notMem β v hs,
    sum_logit β v (H.menu_ne ω.val ω.property)⟩

/-- The finite-sensitivity profile on all supported menus. -/
def logitProfile (H : MenuSupport S) (β : Sensitivity) (v : Valuation S) : ChoiceProfile H :=
  ⟨fun ω s => logit β v ω.val s, logit_feasible H β v⟩

theorem logitProfile_add_const (H : MenuSupport S) (β : Sensitivity) (v : Valuation S) (c : ℝ) :
    logitProfile H β (fun r => v r + c) = logitProfile H β v :=
  Subtype.ext (funext fun ω => funext fun s => logit_add_const β v c ω.val s)

/-- Probability of selecting a class in a period, averaging over available menus. -/
def propensity (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : S → ℝ :=
  selectionMass T (logitProfile T.support β v)

/-- Ex ante reward contribution of a class. -/
def rewardMass (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : S → ℝ :=
  profileRewardMass T (logitProfile T.support β v)

/-- Expected reward conditional on selecting a class. -/
def assessment (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Valuation S :=
  fun s => rewardMass T β v s / propensity T β v s

/-- Probability of a supported menu conditional on selecting the specified class. -/
def conditionalWeight (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)
    (s : S) (ω : Menu T.support) : ℝ :=
  T.parameters.mass ω * logit β v ω.val s / propensity T β v s

variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) (s : S)

theorem propensity_pos : 0 < propensity T β v s := by
  exact Finset.sum_pos (fun ω hω => mul_pos (T.parameters.mass_pos ω)
    ((logit_pos_iff β v ω.val s).2 (mem_menusFor.mp hω))) (menusFor_nonempty T.support s)

theorem propensity_le_availability : propensity T β v s ≤ availability T s :=
  selectionMass_le_availability T (logitProfile T.support β v) s

theorem propensity_le_one : propensity T β v s ≤ 1 :=
  (propensity_le_availability T β v s).trans (availability_le_one T s)

theorem sum_propensity : ∑ i, propensity T β v i = 1 :=
  sum_selectionMass T (logitProfile T.support β v)

theorem assessment_mul_propensity : assessment T β v s * propensity T β v s = rewardMass T β v s :=
  div_mul_cancel₀ _ (propensity_pos T β v s).ne'

theorem conditionalWeight_pos_iff (ω : Menu T.support) :
    0 < conditionalWeight T β v s ω ↔ s ∈ ω.val := by
  simp only [conditionalWeight, div_pos_iff_of_pos_right (propensity_pos T β v s),
    mul_pos_iff_of_pos_left (T.parameters.mass_pos ω), logit_pos_iff]

@[simp] theorem conditionalWeight_of_notMem {ω : Menu T.support} (h : s ∉ ω.val) :
    conditionalWeight T β v s ω = 0 := by simp [conditionalWeight, h]

theorem sum_conditionalWeight : ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω = 1 := by
  simp only [conditionalWeight, ← Finset.sum_div]
  exact div_self (propensity_pos T β v s).ne'

theorem sum_conditionalWeight_univ : ∑ ω, conditionalWeight T β v s ω = 1 := by
  rw [← sum_conditionalWeight T β v s]
  exact (Finset.sum_subset (Finset.subset_univ _) fun ω _ hω =>
    conditionalWeight_of_notMem T β v s (fun h => hω (mem_menusFor.mpr h))).symm

theorem assessment_eq_weightedSum : assessment T β v s =
    ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω * payoff0 T ω.val s := by
  simp only [assessment, rewardMass, profileRewardMass, logitProfile, conditionalWeight,
    Finset.sum_div, div_mul_eq_mul_div]

theorem propensity_add_const (c : ℝ) :
    propensity T β (fun r => v r + c) = propensity T β v := by
  simp only [propensity, logitProfile_add_const]

theorem rewardMass_add_const (c : ℝ) :
    rewardMass T β (fun r => v r + c) = rewardMass T β v := by
  simp only [rewardMass, logitProfile_add_const]

theorem assessment_add_const (c : ℝ) :
    assessment T β (fun r => v r + c) = assessment T β v := by
  funext i
  change rewardMass T β (fun r => v r + c) i / propensity T β (fun r => v r + c) i = _
  rw [rewardMass_add_const, propensity_add_const]
  rfl

theorem conditionalWeight_add_const (c : ℝ) (ω : Menu T.support) :
    conditionalWeight T β (fun r => v r + c) s ω = conditionalWeight T β v s ω := by
  simp only [conditionalWeight, logit_add_const, propensity_add_const]

/-- At zero sensitivity only the supported masses, menu sizes and incidence payoffs matter. -/
theorem assessment_zero : assessment T 0 v s =
    (∑ ω ∈ menusFor T.support s, T.parameters.mass ω / (ω.val.card : ℝ) * payoff0 T ω.val s) /
    (∑ ω ∈ menusFor T.support s, T.parameters.mass ω / (ω.val.card : ℝ)) := by
  have h (ω : Menu T.support) (hω : ω ∈ menusFor T.support s) :
      T.parameters.mass ω * logit 0 v ω.val s = T.parameters.mass ω / (ω.val.card : ℝ) := by
    simp [logit_zero, mem_menusFor.mp hω, div_eq_mul_inv]
  unfold assessment rewardMass profileRewardMass propensity selectionMass logitProfile
  congr 1
  · exact Finset.sum_congr rfl fun ω hω => congrArg (· * payoff0 T ω.val s) (h ω hω)
  · exact Finset.sum_congr rfl h

/-- Least available incidence payoff for each class. -/
def payoffMin (T : ReducedTree S) (s : S) : ℝ :=
  (menusFor T.support s).inf' (menusFor_nonempty T.support s) (fun ω => payoff0 T ω.val s)

/-- Greatest available incidence payoff for each class. -/
def payoffMax (T : ReducedTree S) (s : S) : ℝ :=
  (menusFor T.support s).sup' (menusFor_nonempty T.support s) (fun ω => payoff0 T ω.val s)

theorem payoffMin_le {ω : Menu T.support} (hω : ω ∈ menusFor T.support s) :
    payoffMin T s ≤ payoff0 T ω.val s :=
  Finset.inf'_le _ hω

theorem le_payoffMax {ω : Menu T.support} (hω : ω ∈ menusFor T.support s) :
    payoff0 T ω.val s ≤ payoffMax T s :=
  Finset.le_sup' (fun ν : Menu T.support => payoff0 T ν.val s) hω

theorem payoffMin_le_max : payoffMin T s ≤ payoffMax T s := by
  obtain ⟨ω, hω⟩ := menusFor_nonempty T.support s
  exact (payoffMin_le T s hω).trans (le_payoffMax T s hω)

/-- The closed box of feasible payoff coordinates, including its constant axes. -/
def payoffBox (T : ReducedTree S) : Set (Valuation S) := Set.Icc (payoffMin T) (payoffMax T)

private theorem sum_weight_mul_const (c : ℝ) :
    ∑ ω ∈ menusFor T.support s, conditionalWeight T β v s ω * c = c := by
  rw [← Finset.sum_mul, sum_conditionalWeight, one_mul]

theorem assessment_mem_payoffBox : assessment T β v ∈ payoffBox T := by
  constructor <;> intro i
  · rw [assessment_eq_weightedSum, ← sum_weight_mul_const T β v i (payoffMin T i)]
    exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (payoffMin_le T i hω)
      ((conditionalWeight_pos_iff T β v i ω).2 (mem_menusFor.mp hω)).le
  · rw [assessment_eq_weightedSum, ← sum_weight_mul_const T β v i (payoffMax T i)]
    exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (le_payoffMax T i hω)
      ((conditionalWeight_pos_iff T β v i ω).2 (mem_menusFor.mp hω)).le

/-- Nonconstant coordinates of the conditional assessment lie strictly between their extrema. -/
theorem assessment_lt_extrema (h : payoffMin T s < payoffMax T s) :
    payoffMin T s < assessment T β v s ∧ assessment T β v s < payoffMax T s := by
  rw [assessment_eq_weightedSum]
  have hw (ω : Menu T.support) (hω : ω ∈ menusFor T.support s) :
      0 < conditionalWeight T β v s ω :=
    (conditionalWeight_pos_iff T β v s ω).2 (mem_menusFor.mp hω)
  constructor
  · obtain ⟨ω, hω, hlt⟩ := (Finset.lt_sup'_iff _).1 h
    rw [← sum_weight_mul_const T β v s (payoffMin T s)]
    exact Finset.sum_lt_sum (fun ν hν => mul_le_mul_of_nonneg_left (payoffMin_le T s hν) (hw ν hν).le)
      ⟨ω, hω, mul_lt_mul_of_pos_left hlt (hw ω hω)⟩
  · obtain ⟨ω, hω, hlt⟩ := (Finset.inf'_lt_iff _).1 h
    rw [← sum_weight_mul_const T β v s (payoffMax T s)]
    exact Finset.sum_lt_sum (fun ν hν => mul_le_mul_of_nonneg_left (le_payoffMax T s hν) (hw ν hν).le)
      ⟨ω, hω, mul_lt_mul_of_pos_left hlt (hw ω hω)⟩

theorem assessment_eq_of_payoffMin_eq_max (h : payoffMin T s = payoffMax T s) :
    assessment T β v s = payoffMin T s := by
  have hb := assessment_mem_payoffBox T β v
  exact (hb.2 s).trans_eq h.symm |>.antisymm (hb.1 s)

open Set Filter Topology AffineSubspace

private theorem extend_from_intrinsicInterior {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} {x w : ι → ℝ} (hx : x ∈ intrinsicInterior ℝ K) (hw : w ∈ K) :
    ∃ t < (0 : ℝ), AffineMap.lineMap x w t ∈ K := by
  obtain ⟨p, hp, rfl⟩ := mem_intrinsicInterior.mp hx
  let A := affineSpan ℝ K
  let f (t : ℝ) : A := ⟨AffineMap.lineMap p.val w t,
    A.smul_vsub_vadd_mem t (subset_affineSpan ℝ K hw) p.property p.property⟩
  have hc : Continuous f := AffineMap.lineMap_continuous.subtype_mk _
  have h0 : f 0 = p := Subtype.ext (by simp [f])
  have hn := mem_interior_iff_mem_nhds.mp hp
  rw [← h0] at hn
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), AffineMap.lineMap p.val w t ∈ K :=
    hc.continuousAt.preimage_mem_nhds hn
  exact ht.exists_lt

/-- A point of a finite closed box is in its intrinsic interior exactly when it is
strictly between the endpoints in each positive-width coordinate. -/
theorem mem_intrinsicInterior_Icc_iff {ι : Type*} [Fintype ι] {a b x : ι → ℝ} (hab : a ≤ b) :
    x ∈ intrinsicInterior ℝ (Icc a b) ↔
      x ∈ Icc a b ∧ ∀ i, a i < b i → a i < x i ∧ x i < b i := by
  constructor
  · intro hx
    have hk : x ∈ Icc a b := intrinsicInterior_subset hx
    refine ⟨hk, fun i hwidth => ⟨?_, ?_⟩⟩
    · refine lt_of_le_of_ne (hk.1 i) (fun he => ?_)
      obtain ⟨t, ht, hK⟩ := extend_from_intrinsicInterior hx (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
      have h := hK.1 i
      change a i ≤ t * (b i - x i) + x i at h
      have hneg : t * (b i - x i) < 0 :=
        mul_neg_of_neg_of_pos ht (sub_pos.mpr (he ▸ hwidth))
      linarith
    · refine lt_of_le_of_ne (hk.2 i) (fun he => ?_)
      obtain ⟨t, ht, hK⟩ := extend_from_intrinsicInterior hx (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
      have h := hK.2 i
      change t * (a i - x i) + x i ≤ b i at h
      have hpos : 0 < t * (a i - x i) :=
        mul_pos_of_neg_of_neg ht (sub_neg.mpr (he.symm ▸ hwidth))
      linarith
  · rintro ⟨hk, hv⟩
    let A := affineSpan ℝ (Icc a b)
    let p : A := ⟨x, subset_affineSpan ℝ _ hk⟩
    refine mem_intrinsicInterior.mpr ⟨p, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
    have hcoord (i : ι) : ∀ᶠ z : A in 𝓝 p, a i ≤ z.val i ∧ z.val i ≤ b i := by
      rcases (hab i).lt_or_eq with hi | hi
      · have hc : Continuous (fun z : A => z.val i) := (continuous_apply i).comp continuous_subtype_val
        have hI : Ioo (a i) (b i) ∈ 𝓝 (p.val i) := isOpen_Ioo.mem_nhds (hv i hi)
        have hnear : ∀ᶠ z : A in 𝓝 p, z.val i ∈ Ioo (a i) (b i) :=
          hc.continuousAt.preimage_mem_nhds hI
        exact hnear.mono fun _ hz => ⟨hz.1.le, hz.2.le⟩
      · refine Eventually.of_forall fun z => ?_
        have hfixed : z.val i = a i := by
          refine affineSpan_induction (p := fun y => y i = a i) z.property ?_ ?_
          · intro y hy
            exact le_antisymm ((hy.2 i).trans_eq hi.symm) (hy.1 i)
          · intro c u v w hu hv hw
            change c * (u i - v i) + w i = a i
            simp [hu, hv, hw]
        exact ⟨hfixed.ge, hfixed.le.trans hi.le⟩
    exact (eventually_all.mpr hcoord).mono fun z hz => ⟨fun i => (hz i).1, fun i => (hz i).2⟩

/-- Every input valuation maps to the relative interior of the payoff box
(Appendix B, lines 769–775, PDF p. 56). -/
theorem assessment_mem_intrinsicInterior : assessment T β v ∈ intrinsicInterior ℝ (payoffBox T) :=
  (mem_intrinsicInterior_Icc_iff (payoffMin_le_max T)).2
    ⟨assessment_mem_payoffBox T β v, assessment_lt_extrema T β v⟩

end CQL
