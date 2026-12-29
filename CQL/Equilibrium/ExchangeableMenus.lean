module

public import CQL.Equilibrium.PrimitiveCovariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Size-exchangeable menus without singletons

Proposition D.8, Appendix lines 2363–2401, frozen PDF pp. 76–77.
The focal conditional law is supported on focal menus. At each supported size
every benchmark subset is represented, with the same conditional weight.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (s : S)

/-- Supported numbers of benchmarks accompanying the focal class. -/
def focalSizes : Finset ℕ :=
  (menusFor T.support s).image fun ω => (ω.val.erase s).card

/-- All subsets of the benchmarks at a given size have equal zero-extended menu mass. -/
def SizeExchangeable : Prop :=
  ∀ B B' : Finset S, s ∉ B → s ∉ B' → B.card = B'.card →
    mass0 T (insert s B) = mass0 T (insert s B')

/-- Supported focal menus with exactly `k` benchmarks. -/
def focalMenusAtSize (k : ℕ) : Finset (Menu T.support) :=
  (menusFor T.support s).filter fun ω => (ω.val.erase s).card = k

@[simp] theorem mem_focalMenusAtSize {k : ℕ} {ω : Menu T.support} :
    ω ∈ focalMenusAtSize T s k ↔ s ∈ ω.val ∧ (ω.val.erase s).card = k := by
  simp [focalMenusAtSize]

private theorem size_witness {k : ℕ} (hk : k ∈ focalSizes T s) :
    (focalMenusAtSize T s k).Nonempty := by
  obtain ⟨ω, hω, hcard⟩ := Finset.mem_image.mp hk
  exact ⟨ω, (mem_focalMenusAtSize T s).2 ⟨mem_menusFor.mp hω, hcard⟩⟩

private theorem size_pos {k : ℕ} (hk : k ∈ focalSizes T s)
    (hs : {s} ∉ T.support.menus) : 0 < k := by
  obtain ⟨ω, hω⟩ := size_witness T s hk
  obtain ⟨hmem, hcard⟩ := (mem_focalMenusAtSize T s).1 hω
  by_contra! h
  have he : ω.val.erase s = ∅ := Finset.card_eq_zero.mp (hcard.trans (Nat.eq_zero_of_le_zero h))
  have hsing := Finset.insert_erase hmem
  rw [he, Finset.insert_empty] at hsing
  exact hs (hsing.symm ▸ ω.property)

private theorem eq_mass_of_size (hex : SizeExchangeable T s)
    {ω ν : Menu T.support} {k : ℕ} (hω : ω ∈ focalMenusAtSize T s k)
    (hν : ν ∈ focalMenusAtSize T s k) : T.parameters.mass ω = T.parameters.mass ν := by
  obtain ⟨hsω, hωk⟩ := (mem_focalMenusAtSize T s).1 hω
  obtain ⟨hsν, hνk⟩ := (mem_focalMenusAtSize T s).1 hν
  have he := hex (ω.val.erase s) (ν.val.erase s) (Finset.notMem_erase _ _) (Finset.notMem_erase _ _)
    (hωk.trans hνk.symm)
  simpa only [Finset.insert_erase hsω, Finset.insert_erase hsν, mass0_of_mem T ω.property,
    mass0_of_mem T ν.property] using he

/-- Erasing the focal class enumerates every benchmark subset of a supported size exactly once. -/
private theorem sum_focalMenusAtSize (hex : SizeExchangeable T s) {k : ℕ} (hk : k ∈ focalSizes T s)
    (f : Finset S → ℝ) :
    ∑ ω ∈ focalMenusAtSize T s k, f (ω.val.erase s) =
      ∑ B ∈ (Finset.univ.erase s).powersetCard k, f B := by
  apply Finset.sum_bij (fun (ω : Menu T.support) _ => ω.val.erase s)
  · intro ω hω
    exact Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩, ((mem_focalMenusAtSize T s).1 hω).2⟩
  · intro ω hω ν hν he
    apply Subtype.ext
    have hi := congrArg (insert s) he
    simpa only [Finset.insert_erase ((mem_focalMenusAtSize T s).1 hω).1,
      Finset.insert_erase ((mem_focalMenusAtSize T s).1 hν).1] using hi
  · intro B hB
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
    have hsB : s ∉ B := fun h => Finset.notMem_erase s _ (hsub h)
    obtain ⟨ω, hω⟩ := size_witness T s hk
    obtain ⟨hsω, hωk⟩ := (mem_focalMenusAtSize T s).1 hω
    have he := hex (ω.val.erase s) B (Finset.notMem_erase _ _) hsB (hωk.trans hcard.symm)
    rw [Finset.insert_erase hsω] at he
    have hsupport := (mass0_pos_iff T (insert s B)).mp
      (he ▸ (mass0_pos_iff T ω.val).mpr ω.property)
    refine ⟨⟨insert s B, hsupport⟩, (mem_focalMenusAtSize T s).2 ⟨Finset.mem_insert_self _ _, ?_⟩,
      Finset.erase_insert hsB⟩
    simpa only [Finset.erase_insert hsB] using hcard
  · exact fun _ _ => rfl

/-- A constant incidence payoff pins its entire coordinate of the payoff box. -/
theorem eq_of_mem_payoffBox_of_constant {i : S} {c : ℝ} {v : Valuation S}
    (hi : ∀ ω : Menu T.support, i ∈ ω.val → payoff0 T ω.val i = c) (hv : v ∈ payoffBox T) :
    v i = c := by
  apply le_antisymm ((hv.2 i).trans ?_) ((le_trans ?_ (hv.1 i)))
  · exact Finset.sup'_le _ _ fun ω hω => (hi ω (mem_menusFor.mp hω)).le
  · exact Finset.le_inf' _ _ fun ω hω => (hi ω (mem_menusFor.mp hω)).ge

/-- A constant-payoff row has zero covariance with every class share. -/
theorem payoffCrowdingCovariance_eq_zero_of_constant (β : Sensitivity) (v : Valuation S)
    (i j : S) {c : ℝ} (hi : ∀ ω : Menu T.support, i ∈ ω.val → payoff0 T ω.val i = c) :
    payoffCrowdingCovariance T β v i j = 0 := by
  have hmean : finiteExpectation (conditionalWeight T β v i) (fun ω => payoff0 T ω.val i) = c := by
    rw [conditionalExpectation_eq_sum_menusFor]
    calc
      _ = ∑ ω ∈ menusFor T.support i, conditionalWeight T β v i ω * c :=
        Finset.sum_congr rfl fun ω hω => by rw [hi ω (mem_menusFor.mp hω)]
      _ = c := by rw [← Finset.sum_mul, sum_conditionalWeight, one_mul]
  rw [payoffCrowdingCovariance, finiteCovariance_eq_centered, hmean, conditionalExpectation_eq_sum_menusFor]
  exact Finset.sum_eq_zero fun ω hω => by simp [hi ω (mem_menusFor.mp hω)]

omit [Fintype S] in
private theorem logit_on_focal_menu (β : Sensitivity) (v : Valuation S) (c : ℝ)
    (hv : ∀ j, j ≠ s → v j = c) {ω : Finset S} (hs : s ∈ ω) :
    let a := Real.exp ((β : ℝ) * (v s - c))
    let k : ℝ := (ω.erase s).card
    logit β v ω s = a / (a + k) ∧
      ∀ r, r ≠ s → logit β v ω r = if r ∈ ω.erase s then 1 / (a + k) else 0 := by
  let a := Real.exp ((β : ℝ) * (v s - c))
  let b := Real.exp ((β : ℝ) * c)
  have he : Real.exp ((β : ℝ) * v s) = a * b := by
    dsimp [a, b]
    rw [← Real.exp_add]
    congr 1
    ring
  have hd : logitDenom β v ω = (a + ((ω.erase s).card : ℝ)) * b := calc
    _ = Real.exp ((β : ℝ) * v s) + ∑ j ∈ ω.erase s, Real.exp ((β : ℝ) * v j) := by
      unfold logitDenom
      exact (Finset.add_sum_erase _ _ hs).symm
    _ = a * b + ∑ _j ∈ ω.erase s, b := by
      rw [he]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [hv j (Finset.mem_erase.mp hj).1]
    _ = _ := by simp [add_mul]
  dsimp only
  constructor
  · rw [logit_of_mem β v hs, he, hd]
    exact mul_div_mul_right _ _ (Real.exp_pos _).ne'
  · intro r hr
    by_cases hrω : r ∈ ω
    · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hr, hrω⟩), logit_of_mem β v hrω, hv r hr, hd]
      simpa only [one_mul] using mul_div_mul_right 1 (a + ((ω.erase s).card : ℝ)) (Real.exp_pos ((β : ℝ) * c)).ne'
    · simp [hrω]

omit [Fintype S] in
private theorem powersetCard_rival_sum (E : Finset S) {r : S} (hr : r ∈ E)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∑ B ∈ E.powersetCard k, (if r ∈ B then 1 / (a + k) else 0) =
      ((E.powersetCard k).card : ℝ) * (k / ((E.card : ℝ) * (a + k))) := by
  have hm := Finset.card_pos.mpr ⟨r, hr⟩
  have hcount := Finset.card_filter_powersetCard_subset {r} E k
    (Finset.singleton_subset_iff.mpr hr) (by rw [Finset.card_singleton]; omega)
  simp only [Finset.singleton_subset_iff, Finset.card_singleton] at hcount
  have hbin : E.card * (E.card - 1).choose (k - 1) = E.card.choose k * k := by
    have h := Nat.add_one_mul_choose_eq (E.card - 1) (k - 1)
    simpa [Nat.sub_add_cancel hm, Nat.sub_add_cancel hk] using h
  have hreal : (E.card : ℝ) * ((E.card - 1).choose (k - 1) : ℝ) = (E.card.choose k : ℝ) * k := by
    exact_mod_cast hbin
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount, Finset.card_powersetCard]
  have hm' : (0 : ℝ) < E.card := by exact_mod_cast hm
  have hden : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
  field_simp [hm'.ne', hden.ne']
  linarith

/-- Distribution of the number of benchmarks conditional on selection of the focal class. -/
def focalSizeWeight (β : Sensitivity) (v : Valuation S) (k : ℕ) : ℝ :=
  ∑ ω ∈ focalMenusAtSize T s k, conditionalWeight T β v s ω

theorem focalSizeWeight_pos (β : Sensitivity) (v : Valuation S) {k : ℕ} (hk : k ∈ focalSizes T s) :
    0 < focalSizeWeight T s β v k :=
  Finset.sum_pos (fun ω hω => (conditionalWeight_pos_iff T β v s ω).2
    ((mem_focalMenusAtSize T s).1 hω).1) (size_witness T s hk)

theorem sum_focalSizeWeight (β : Sensitivity) (v : Valuation S) :
    ∑ k ∈ focalSizes T s, focalSizeWeight T s β v k = 1 := by
  rw [← sum_conditionalWeight T β v s]
  exact Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem _ hω) _

/-- On a supported size, the joint conditional expectation of the rival's share and the
size indicator is the size probability times the printed ratio `k / (m * (a + k))`. -/
theorem conditionalRivalShare_at_size (β : Sensitivity) (v : Valuation S) (c : ℝ)
    (hex : SizeExchangeable T s) (hs : {s} ∉ T.support.menus)
    (hv : ∀ j, j ≠ s → v j = c) {r : S} (hr : r ≠ s) {k : ℕ} (hk : k ∈ focalSizes T s) :
    let a := Real.exp ((β : ℝ) * (v s - c))
    ∑ ω ∈ focalMenusAtSize T s k, conditionalWeight T β v s ω * logit β v ω.val r =
      focalSizeWeight T s β v k * (k / (((Finset.univ.erase s).card : ℝ) * (a + k))) := by
  let a := Real.exp ((β : ℝ) * (v s - c))
  let E := Finset.univ.erase s
  obtain ⟨ν, hν⟩ := size_witness T s hk
  let w := T.parameters.mass ν * (a / (a + k)) / propensity T β v s
  have hw (ω : Menu T.support) (hω : ω ∈ focalMenusAtSize T s k) :
      conditionalWeight T β v s ω = w := by
    obtain ⟨hmem, hcard⟩ := (mem_focalMenusAtSize T s).1 hω
    rw [conditionalWeight, eq_mass_of_size T s hex hω hν,
      (logit_on_focal_menu s β v c hv hmem).1, hcard]
  have hsum (f : Finset S → ℝ) :
      ∑ ω ∈ focalMenusAtSize T s k, conditionalWeight T β v s ω * f (ω.val.erase s) =
        w * ∑ B ∈ E.powersetCard k, f B := by
    rw [← sum_focalMenusAtSize T s hex hk f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω hω => by rw [hw ω hω]
  have htotal := hsum (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at htotal
  change _ = focalSizeWeight T s β v k * (k / ((E.card : ℝ) * (a + k)))
  calc
    _ = ∑ ω ∈ focalMenusAtSize T s k, conditionalWeight T β v s ω *
          (if r ∈ ω.val.erase s then 1 / (a + k) else 0) := by
      apply Finset.sum_congr rfl
      intro ω hω
      obtain ⟨hmem, hcard⟩ := (mem_focalMenusAtSize T s).1 hω
      rw [(logit_on_focal_menu s β v c hv hmem).2 r hr, hcard]
    _ = w * ∑ B ∈ E.powersetCard k, (if r ∈ B then 1 / (a + k) else 0) :=
      hsum (fun B => if r ∈ B then 1 / (a + k) else 0)
    _ = _ := by
      rw [powersetCard_rival_sum E (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩)
        (size_pos T s hk hs) (Real.exp_pos _), focalSizeWeight, htotal, mul_assoc]

private theorem conditional_moment_by_size (β : Sensitivity) (v : Valuation S)
    (f g : Menu T.support → ℝ) (F G : ℕ → ℝ)
    (hf : ∀ ω : Menu T.support, s ∈ ω.val → f ω = F (ω.val.erase s).card)
    (hg : ∀ k ∈ focalSizes T s, ∑ ω ∈ focalMenusAtSize T s k, conditionalWeight T β v s ω * g ω =
      focalSizeWeight T s β v k * G k) :
    finiteExpectation (conditionalWeight T β v s) (fun ω => f ω * g ω) =
      ∑ k ∈ focalSizes T s, focalSizeWeight T s β v k * (F k * G k) := by
  rw [conditionalExpectation_eq_sum_menusFor]
  calc
    _ = ∑ k ∈ focalSizes T s, ∑ ω ∈ focalMenusAtSize T s k,
          conditionalWeight T β v s ω * (f ω * g ω) :=
      (Finset.sum_fiberwise_of_maps_to (fun ω hω => Finset.mem_image_of_mem _ hω) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        _ = F k * ∑ ω ∈ focalMenusAtSize T s k, conditionalWeight T β v s ω * g ω := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ω hω
          obtain ⟨hmem, hcard⟩ := (mem_focalMenusAtSize T s).1 hω
          rw [hf ω hmem, hcard]
          ring
        _ = _ := by rw [hg k hk]; ring

/-- The focal covariance is exactly the covariance of `h(k)` and the size-conditioned rival
share under the distribution of size after choosing the focal class. -/
theorem payoffCrowdingCovariance_eq_sizeCovariance (β : Sensitivity) (v : Valuation S)
    (c : ℝ) (h : ℕ → ℝ) (hex : SizeExchangeable T s) (hs : {s} ∉ T.support.menus)
    (hv : ∀ j, j ≠ s → v j = c)
    (hf : ∀ ω : Menu T.support, s ∈ ω.val → payoff0 T ω.val s = h (ω.val.erase s).card)
    {r : S} (hr : r ≠ s) :
    let a := Real.exp ((β : ℝ) * (v s - c))
    payoffCrowdingCovariance T β v s r =
      finiteCovariance (fun k : ↥(focalSizes T s) => focalSizeWeight T s β v k)
        (fun k => h k) (fun k => (k.val : ℝ) / (((Finset.univ.erase s).card : ℝ) * (a + k.val))) := by
  let d : ℕ → ℝ := fun k => k / (((Finset.univ.erase s).card : ℝ) *
    (Real.exp ((β : ℝ) * (v s - c)) + k))
  let p : Menu T.support → ℝ := fun ω => payoff0 T ω.val s
  let q : Menu T.support → ℝ := fun ω => logit β v ω.val r
  have hd (k) (hk : k ∈ focalSizes T s) : ∑ ω ∈ focalMenusAtSize T s k,
      conditionalWeight T β v s ω * q ω = focalSizeWeight T s β v k * d k :=
    conditionalRivalShare_at_size T s β v c hex hs hv hr hk
  have h1 (k) (_ : k ∈ focalSizes T s) : ∑ ω ∈ focalMenusAtSize T s k,
      conditionalWeight T β v s ω * 1 = focalSizeWeight T s β v k * 1 := by
    simp [focalSizeWeight]
  have hjoint := conditional_moment_by_size T s β v p q h d hf hd
  have hpay := conditional_moment_by_size T s β v p (fun _ => 1) h (fun _ => 1) hf h1
  have hrival := conditional_moment_by_size T s β v (fun _ => 1) q (fun _ => 1) d (fun _ _ => rfl) hd
  simp only [mul_one, one_mul] at hpay hrival
  change finiteCovariance (conditionalWeight T β v s) p q =
    finiteCovariance (fun k : ↥(focalSizes T s) => focalSizeWeight T s β v k)
      (fun k => h k) (fun k => d k)
  rw [finiteCovariance, hjoint, hpay, hrival]
  simp only [finiteCovariance, finiteExpectation]
  rw [Finset.sum_coe_sort _ (fun k => focalSizeWeight T s β v k * (h k * d k)),
    Finset.sum_coe_sort _ (fun k => focalSizeWeight T s β v k * h k),
    Finset.sum_coe_sort _ (fun k => focalSizeWeight T s β v k * d k)]

private theorem finiteCovariance_nonpos_of_pairwise {I : Type*} [Fintype I] (w f d : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hfd : ∀ i j, (f i - f j) * (d i - d j) ≤ 0) : finiteCovariance w f d ≤ 0 := by
  let joint := ∑ i, w i * f i * d i
  have hrow (i) :
      ∑ j, w i * w j * ((f i - f j) * (d i - d j)) =
        w i * f i * d i - w i * f i * (∑ j, w j * d j) -
          w i * d i * (∑ j, w j * f j) + w i * joint := by
    have hexp (j) : w i * w j * ((f i - f j) * (d i - d j)) =
        w i * f i * d i * w j - w i * f i * (w j * d j) -
          w i * d i * (w j * f j) + w i * (w j * f j * d j) := by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, joint]
  have hsign : ∑ i, ∑ j, w i * w j * ((f i - f j) * (d i - d j)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i) (hw j)) (hfd i j)
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at hsign
  change (∑ i, w i * (f i * d i)) - (∑ i, w i * f i) * (∑ i, w i * d i) ≤ 0
  simp only [← mul_assoc]
  dsimp only [joint] at hsign
  linarith

private theorem monotone_rival_share (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
    Monotone (fun k : ℕ => (k : ℝ) / ((m : ℝ) * (a + k))) := by
  intro k j hkj
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
  apply (div_le_div_iff₀ (mul_pos hm' (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)))
    (mul_pos hm' (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg j)))).2
  have h := mul_le_mul_of_nonneg_left hkj' (mul_pos hm' ha).le
  linarith

/-- Proposition D.8. The nonincreasing focal payoff is compared only on supported sizes.
All distinct ordered pairs satisfy corrective feedback throughout the payoff box. -/
theorem payoffCrowdingCovariance_nonpos_of_sizeExchangeable (c : ℝ) (h : ℕ → ℝ)
    (hm : 2 ≤ (Finset.univ.erase s).card) (hs : ∀ j : S, {j} ∉ T.support.menus)
    (hc : ∀ (ω : Menu T.support) (j : S), j ≠ s → j ∈ ω.val → payoff0 T ω.val j = c)
    (hex : SizeExchangeable T s)
    (hf : ∀ ω : Menu T.support, s ∈ ω.val → payoff0 T ω.val s = h (ω.val.erase s).card)
    (hh : AntitoneOn h (↑(focalSizes T s) : Set ℕ))
    (β : Sensitivity) (v : Valuation S) (hv : v ∈ payoffBox T) (i j : S) (hij : i ≠ j) :
    payoffCrowdingCovariance T β v i j ≤ 0 := by
  by_cases hi : i = s
  · subst i
    have hv' (r) (hr : r ≠ s) : v r = c :=
      eq_of_mem_payoffBox_of_constant T (fun ω => hc ω r hr) hv
    rw [payoffCrowdingCovariance_eq_sizeCovariance T s β v c h hex (hs s) hv' hf hij.symm]
    apply finiteCovariance_nonpos_of_pairwise
    · exact fun k => (focalSizeWeight_pos T s β v k.property).le
    · rw [Finset.sum_coe_sort, sum_focalSizeWeight]
    · intro k l
      have hd := monotone_rival_share _ (by omega : 0 < (Finset.univ.erase s).card)
        _ (Real.exp_pos ((β : ℝ) * (v s - c)))
      rcases le_total k.val l.val with hkl | hlk
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hh k.property l.property hkl))
          (sub_nonpos.mpr (hd hkl))
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hh l.property k.property hlk))
          (sub_nonneg.mpr (hd hlk))
  · exact (payoffCrowdingCovariance_eq_zero_of_constant T β v i j (fun ω => hc ω i hi)).le

end CQL
