module

public import CQL.Core.Equilibrium
public import CQL.Equilibrium.PrimitiveCovariance
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate singleton payoffs

The centered seven-menu tree in Corollary D.7, frozen PDF p. 75,
Appendix TeX lines 2252–2289.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CQL.IntermediateSingleton

/-- All seven nonempty subsets of the three named classes. -/
def support : MenuSupport (Fin 3) where
  menus := Finset.univ.erase ∅
  support_ne := ⟨{0}, by simp⟩
  menu_ne := fun _ h => Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h).1
  covers := fun s => ⟨{s}, by simp, by simp⟩

@[simp] theorem mem_support (ω : Finset (Fin 3)) : ω ∈ support.menus ↔ ω.Nonempty := by
  simp [support, Finset.nonempty_iff_ne_empty]

/-- Numerator of the menu probability in units of 1/61. -/
def massUnits (ω : Finset (Fin 3)) : ℕ := if ω.card = 3 then 1 else 10

/-- The incidence payoff depends only on menu size. -/
def payoffUnits (ω : Finset (Fin 3)) : ℕ :=
  if ω.card = 1 then 1 else if ω.card = 2 then 0 else 2

private theorem sum_massUnits : ∑ ω : Menu support, massUnits ω.val = 61 := by decide

/-- The source tree realized in the shared finite reduced model. -/
def tree : ReducedTree (Fin 3) where
  support := support
  parameters := {
    mass := fun ω => (massUnits ω.val : ℝ) / 61
    mass_pos := by intro ω; unfold massUnits; split <;> norm_num
    sum_mass := by rw [← Finset.sum_div, ← Nat.cast_sum, sum_massUnits]; norm_num
    payoff := fun i => (payoffUnits i.1.val : ℝ) }

/-- Exact support, probability coordinates and incidence coordinates of D.7. -/
def IsCenter (T : ReducedTree (Fin 3)) : Prop :=
  (∀ ω : Finset (Fin 3), ω ∈ T.support.menus ↔ ω.Nonempty) ∧
  (∀ ω : Menu T.support, T.parameters.mass ω = if ω.val.card = 3 then 1 / 61 else 10 / 61) ∧
  (∀ i : Incidence T.support, T.parameters.payoff i =
    if i.1.val.card = 1 then 1 else if i.1.val.card = 2 then 0 else 2)

theorem isCenter_tree : IsCenter tree := by
  refine ⟨mem_support, fun ω => ?_, fun i => ?_⟩
  · change (massUnits ω.val : ℝ) / 61 = _
    unfold massUnits
    split <;> norm_num
  · change (payoffUnits i.1.val : ℝ) = _
    unfold payoffUnits
    split <;> simp_all

theorem eq_tree_of_isCenter {T : ReducedTree (Fin 3)} (h : IsCenter T) : T = tree := by
  rcases T with ⟨⟨ms, h₁, h₂, h₃⟩, ⟨m, hm, hsum, u⟩⟩
  rcases h with ⟨hs, hp, hu⟩
  have he : ms = support.menus := Finset.ext fun ω => (hs ω).trans (mem_support ω).symm
  subst ms
  have hm' : m = tree.parameters.mass := funext fun ω => (hp ω).trans (isCenter_tree.2.1 ω).symm
  have hu' : u = tree.parameters.payoff := funext fun i => (hu i).trans (isCenter_tree.2.2 i).symm
  subst m
  subst u
  rfl

theorem singleton_supported (s : Fin 3) : {s} ∈ tree.support.menus :=
  (mem_support _).2 (Finset.singleton_nonempty _)

theorem binary_supported (s r : Fin 3) : {s,r} ∈ tree.support.menus :=
  (mem_support _).2 (Finset.insert_nonempty _ _)

theorem cooccurring (s r : Fin 3) : (pairMenus tree s r).Nonempty :=
  ⟨⟨{s,r}, binary_supported s r⟩, by simp⟩

theorem payoff_on (ω : Menu tree.support) {s : Fin 3} (hs : s ∈ ω.val) :
    payoff0 tree ω.val s = (payoffUnits ω.val : ℝ) :=
  payoff0_of_mem tree ω.property hs

theorem singleton_mass (s : Fin 3) : mass0 tree {s} = 10 / 61 := by
  rw [mass0_of_mem tree (singleton_supported s), isCenter_tree.2.1]
  simp

theorem singleton_payoff (s : Fin 3) : payoff0 tree {s} s = 1 := by
  rw [payoff0_of_mem tree (singleton_supported s) (Finset.mem_singleton_self s), isCenter_tree.2.2]
  simp

theorem binary_mass {s r : Fin 3} (hne : s ≠ r) : mass0 tree {s,r} = 10 / 61 := by
  rw [mass0_of_mem tree (binary_supported s r), isCenter_tree.2.1]
  simp [Finset.card_pair hne]

theorem binary_payoff {s r : Fin 3} (hne : s ≠ r) : payoff0 tree {s,r} s = 0 := by
  rw [payoff0_of_mem tree (binary_supported s r) (Finset.mem_insert_self _ _), isCenter_tree.2.2]
  simp [Finset.card_pair hne]

theorem payoffMin_eq (s : Fin 3) : payoffMin tree s = 0 := by
  have hr : ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j := by decide
  obtain ⟨r, hr⟩ := hr s
  have hb : (⟨{s,r}, binary_supported s r⟩ : Menu tree.support) ∈ menusFor tree.support s :=
    mem_menusFor.mpr (Finset.mem_insert_self _ _)
  apply le_antisymm ((payoffMin_le tree s hb).trans_eq (binary_payoff hr))
  exact Finset.le_inf' _ _ fun ω hω => (payoff_on ω (mem_menusFor.mp hω)).symm ▸ Nat.cast_nonneg _

theorem pairPayoffMax_eq (s r : Fin 3) :
    (pairMenus tree s r).sup' (cooccurring s r) (fun ω => payoff0 tree ω.val s) = 2 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro ω hω
    rw [payoff_on ω ((mem_pairMenus tree s r).1 hω).1]
    unfold payoffUnits
    split_ifs <;> norm_num
  · let top : Menu tree.support := ⟨Finset.univ, (mem_support _).2 Finset.univ_nonempty⟩
    have htop : top ∈ pairMenus tree s r := by simp [top]
    have hpay : payoff0 tree top.val s = 2 := by
      rw [payoff_on top (Finset.mem_univ _)]
      norm_num [top, payoffUnits]
    exact hpay ▸ (Finset.le_sup' (fun ω : Menu tree.support => payoff0 tree ω.val s) htop)

private theorem sums_available : ∀ s : Fin 3,
    ∑ ω ∈ menusFor tree.support s, massUnits ω.val = 31 := by decide

theorem availability_eq (s : Fin 3) : availability tree s = 31 / 61 := by
  change (∑ ω ∈ menusFor tree.support s, (massUnits ω.val : ℝ) / 61) = 31 / 61
  rw [← Finset.sum_div, ← Nat.cast_sum, sums_available]
  norm_num

theorem higherPairMass_eq (s r : Fin 3) (hne : s ≠ r) : higherPairMass tree s r = 1 / 61 := by
  have hh : ∀ i j : Fin 3, i ≠ j →
      ∑ ω ∈ (pairMenus tree i j).filter (fun ω => ({i,j} : Finset _) ⊂ ω.val), massUnits ω.val = 1 := by
    decide
  change (∑ ω ∈ (pairMenus tree s r).filter (fun ω => ({s,r} : Finset _) ⊂ ω.val),
    (massUnits ω.val : ℝ) / 61) = 1 / 61
  rw [← Finset.sum_div, ← Nat.cast_sum, hh s r hne, Nat.cast_one]

theorem lowerBound_eq (s : Fin 3) : primitiveLowerBound tree s = 10 / 31 := by
  rw [primitiveLowerBound, payoffMin_eq, singleton_mass, singleton_payoff, availability_eq]
  norm_num

theorem upperBound_eq {s r : Fin 3} (hne : s ≠ r) :
    primitiveUpperBound tree s r (cooccurring s r) = 2 / 11 := by
  unfold primitiveUpperBound
  rw [binary_mass hne, higherPairMass_eq s r hne, pairPayoffMax_eq, binary_payoff hne]
  norm_num

/-- Each ordered distinct pair has a strict covariance at every ambient valuation, with a
uniform 48/341 gap between the two means. -/
theorem finite_bounds (β : Sensitivity) (v : Valuation (Fin 3)) {s r : Fin 3} (hne : s ≠ r) :
    10 / 31 ≤ assessment tree β v s ∧ displacedMean tree β v s r ≤ 2 / 11 ∧
    48 / 341 ≤ assessment tree β v s - displacedMean tree β v s r ∧
    payoffCrowdingCovariance tree β v s r < 0 := by
  have hl := primitiveLowerBound_le_assessment tree β v s (singleton_supported s)
  have hu := displacedMean_le_primitiveUpperBound tree β v s r (cooccurring s r) (binary_supported s r)
  rw [lowerBound_eq] at hl
  rw [upperBound_eq hne] at hu
  refine ⟨hl, hu, by linarith, ?_⟩
  rw [payoffCrowdingCovariance_eq tree β v s r (cooccurring s r)]
  exact mul_neg_of_pos_of_neg (rivalExpectation_pos tree β v s r (cooccurring s r)) (by linarith)

/-- For equal class valuations every supported row is uniform, at any sensitivity. -/
theorem uniform_choice (β : Sensitivity) (c : ℝ) (ω : Menu tree.support) (s : Fin 3) :
    logit β (fun _ => c) ω.val s = if s ∈ ω.val then 1 / (ω.val.card : ℝ) else 0 := by
  by_cases hs : s ∈ ω.val
  · rw [logit_of_mem β _ hs, ite_eq_left hs]
    simp only [logitDenom, Finset.sum_const, nsmul_eq_mul]
    field_simp [(Real.exp_pos ((β : ℝ) * c)).ne', (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩) :
      0 < (ω.val.card : ℝ)).ne']
  · simp [hs]

/-- Number of sixths assigned to a class when uniform on this menu. -/
private def sixths (ω : Finset (Fin 3)) : ℕ := 6 / ω.card

private theorem sixths_spec : ∀ ω : Menu tree.support, sixths ω.val * ω.val.card = 6 := by decide

private theorem uniform_choice_sixths (β : Sensitivity) (c : ℝ) (ω : Menu tree.support)
    {s : Fin 3} (hs : s ∈ ω.val) : logit β (fun _ => c) ω.val s = (sixths ω.val : ℝ) / 6 := by
  rw [uniform_choice, ite_eq_left hs]
  apply (div_eq_div_iff (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, hs⟩) : 0 < (ω.val.card : ℝ)).ne'
    (by norm_num : (6 : ℝ) ≠ 0)).2
  have he : (sixths ω.val : ℝ) * (ω.val.card : ℝ) = 6 := by exact_mod_cast sixths_spec ω
  linarith

private theorem uniform_totals : ∀ s : Fin 3,
    (∑ ω ∈ menusFor tree.support s, massUnits ω.val * sixths ω.val) = 122 ∧
    (∑ ω ∈ menusFor tree.support s, massUnits ω.val * sixths ω.val * payoffUnits ω.val) = 64 := by
  decide

theorem uniform_propensity (β : Sensitivity) (c : ℝ) (s : Fin 3) :
    propensity tree β (fun _ => c) s = 1 / 3 := by
  change (∑ ω ∈ menusFor tree.support s, (massUnits ω.val : ℝ) / 61 * logit β (fun _ => c) ω.val s) = _
  calc
    _ = ∑ ω ∈ menusFor tree.support s, ((massUnits ω.val * sixths ω.val : ℕ) : ℝ) / 366 := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [uniform_choice_sixths β c ω (mem_menusFor.mp hω), Nat.cast_mul]
      ring
    _ = _ := by rw [← Finset.sum_div, ← Nat.cast_sum, (uniform_totals s).1]; norm_num

theorem uniform_rewardMass (β : Sensitivity) (c : ℝ) (s : Fin 3) :
    rewardMass tree β (fun _ => c) s = 32 / 183 := by
  change (∑ ω ∈ menusFor tree.support s,
    (massUnits ω.val : ℝ) / 61 * logit β (fun _ => c) ω.val s * payoff0 tree ω.val s) = _
  calc
    _ = ∑ ω ∈ menusFor tree.support s,
        ((massUnits ω.val * sixths ω.val * payoffUnits ω.val : ℕ) : ℝ) / 366 := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [uniform_choice_sixths β c ω (mem_menusFor.mp hω), payoff_on ω (mem_menusFor.mp hω),
        Nat.cast_mul, Nat.cast_mul]
      ring
    _ = _ := by rw [← Finset.sum_div, ← Nat.cast_sum, (uniform_totals s).2]; norm_num

theorem uniform_assessment (β : Sensitivity) (c : ℝ) (s : Fin 3) :
    assessment tree β (fun _ => c) s = 32 / 61 := by
  change rewardMass tree β (fun _ => c) s / propensity tree β (fun _ => c) s = _
  rw [uniform_rewardMass, uniform_propensity]
  norm_num

theorem isSVE_uniform (β : Sensitivity) : IsSVE tree β (fun _ => 32 / 61) :=
  funext fun s => (uniform_assessment β _ s).symm

/-- All centered finite-sensitivity conclusions concerning the gap, sign, explicit
fixed point and its row choices. The hypotheses fix exactly the primitives of D.7. -/
theorem finite_center {T : ReducedTree (Fin 3)} (h : IsCenter T) (β : Sensitivity) :
    (∀ (v : Valuation (Fin 3)) (s r : Fin 3), s ≠ r →
      10 / 31 ≤ assessment T β v s ∧ displacedMean T β v s r ≤ 2 / 11 ∧
      48 / 341 ≤ assessment T β v s - displacedMean T β v s r ∧
      payoffCrowdingCovariance T β v s r < 0) ∧
    IsSVE T β (fun _ => 32 / 61) ∧ (∀ (ω : Menu T.support) (s : Fin 3),
      logit β (fun _ => 32 / 61) ω.val s = if s ∈ ω.val then 1 / (ω.val.card : ℝ) else 0) := by
  cases eq_tree_of_isCenter h
  exact ⟨fun v _ _ hne => finite_bounds β v hne, isSVE_uniform β, uniform_choice β _⟩

/-- Raising rival valuations while holding the focal coordinate fixed increases the focal
assessment weakly. Integrate the actual row derivative on the segment between valuations. -/
private theorem assessment_le_of_order_at_equal (β : Sensitivity) (v w : Valuation (Fin 3)) (s : Fin 3)
    (hle : v ≤ w) (hs : v s = w s) : assessment tree β v s ≤ assessment tree β w s := by
  let L : ℝ → Valuation (Fin 3) := AffineMap.lineMap v w
  let f := fun t => assessment tree β (L t) s
  let d := fun t => fderiv ℝ (assessment tree β) (L t) (w - v) s
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have hg := hasFDerivAt_assessment tree β (L t)
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) s _).comp (L t) hg).comp_hasDerivAt t
      (AffineMap.hasDerivAt_lineMap (a := v) (b := w))
    simpa only [f, d, L, hg.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Function.comp_def] using h
  have hn : 0 ≤ d := by
    intro t
    change 0 ≤ fderiv ℝ (assessment tree β) (L t) (w - v) s
    rw [fderiv_assessment_apply_eq_sum_cov]
    apply Finset.sum_nonneg
    intro r _
    by_cases he : s = r
    · subst r
      simp [Pi.sub_apply, hs]
    · have hcov := (finite_bounds β (L t) he).2.2.2
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr β.coe_nonneg) hcov.le)
        (sub_nonneg.mpr (hle r))
  simpa [f, L] using monotone_of_hasDerivAt_nonneg hd hn (show (0 : ℝ) ≤ 1 by norm_num)

/-- At a maximal equilibrium coordinate, raising all other coordinates to its value
bounds it above by 32/61. Lowering to a minimal coordinate gives the opposite bound. -/
theorem isSVE_iff {T : ReducedTree (Fin 3)} (h : IsCenter T) (β : Sensitivity) (v : Valuation (Fin 3)) :
    IsSVE T β v ↔ v = fun _ => 32 / 61 := by
  cases eq_tree_of_isCenter h
  refine ⟨fun hv => ?_, fun he => he ▸ isSVE_uniform β⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image v Finset.univ_nonempty
  have hhi := assessment_le_of_order_at_equal β v (fun _ => v i) i (fun s => hi s (Finset.mem_univ _)) rfl
  have hlo := assessment_le_of_order_at_equal β (fun _ => v j) v j (fun s => hj s (Finset.mem_univ _)) rfl
  rw [← congrFun hv i, uniform_assessment] at hhi
  rw [← congrFun hv j, uniform_assessment] at hlo
  exact funext fun s => le_antisymm ((hi s (Finset.mem_univ _)).trans hhi)
    (hlo.trans (hj s (Finset.mem_univ _)))

end CQL.IntermediateSingleton
