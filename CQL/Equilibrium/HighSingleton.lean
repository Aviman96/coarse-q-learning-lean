module

public import CQL.Equilibrium.PrimitiveCovariance
public import CQL.Welfare.SingletonShifts

/-! The quantitative high-singleton-shift covariance bound, Appendix D.4, equation
(D.7), lines 1972–2028 (physical p. 72). Every estimate holds on the whole score
space and at every finite nonnegative sensitivity. -/
@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

abbrev shift (z : ℝ) : ReducedTree S := singletonShift T (fun _ => z)

/-- The undirected edge relation consists of distinct jointly available labels. -/
def Connected : Prop := ∀ s t : S, Relation.ReflTransGen (fun i j => i ≠ j ∧ (pairMenus T i j).Nonempty) s t

structure Assumptions : Prop where
  two : 2 ≤ Fintype.card S
  connected : Connected T
  singleton : ∀ s, {s} ∈ T.support.menus

def competitive (s : S) : Finset (Menu T.support) :=
  (menusFor T.support s).filter fun ω => 2 ≤ ω.val.card

theorem mem_competitive {s : S} {ω : Menu T.support} :
    ω ∈ competitive T s ↔ s ∈ ω.val ∧ 2 ≤ ω.val.card := by simp [competitive]

theorem competitive_nonempty (h : Assumptions T) (s : S) : (competitive T s).Nonempty := by
  obtain ⟨t,ht⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card S by have ht := h.two; omega) s
  obtain ⟨r,⟨hsr,⟨ω,hω⟩⟩,_⟩ := (h.connected s t).cases_head.resolve_left ht.symm
  obtain ⟨hs,hr⟩ := (mem_pairMenus T s r).mp hω
  exact ⟨ω,(mem_competitive T).2 ⟨hs,one_lt_card_iff.mpr ⟨s,r,hs,hr,hsr⟩⟩⟩

def low (h : Assumptions T) (s : S) : ℝ := (competitive T s).inf' (competitive_nonempty T h s) (fun ω => payoff0 T ω.val s)
def high (h : Assumptions T) (s : S) : ℝ := (competitive T s).sup' (competitive_nonempty T h s) (fun ω => payoff0 T ω.val s)
def alpha (s : S) : ℝ := mass0 T {s} / availability T s
def anchor (s : S) : ℝ := payoff0 T {s} s

def localCutoff (h : Assumptions T) (s : S) : ℝ :=
  (high T h s - (1-alpha T s)*low T h s) / alpha T s - anchor T s

def covarianceCutoff (h : Assumptions T) : ℝ :=
  univ.sup' (by have : Nonempty S := T.support.nonempty_class; exact univ_nonempty) (localCutoff T h)

theorem localCutoff_le (h : Assumptions T) (s : S) : localCutoff T h s ≤ covarianceCutoff T h :=
  le_sup' (localCutoff T h) (mem_univ s)

theorem alpha_pos (h : Assumptions T) (s : S) : 0 < alpha T s :=
  div_pos ((mass0_pos_iff T _).2 (h.singleton s)) (availability_pos T s)

theorem low_le_high (h : Assumptions T) (s : S) : low T h s ≤ high T h s := by
  obtain ⟨ω,hω⟩ := competitive_nonempty T h s
  exact (inf'_le _ hω).trans (le_sup' (fun ν : Menu T.support => payoff0 T ν.val s) hω)

theorem competitive_of_ne_singleton {s : S} {ω : Menu T.support} (hs : s ∈ ω.val)
    (hne : ω.val ≠ {s}) : ω ∈ competitive T s := by
  apply (mem_competitive T).2
  refine ⟨hs,?_⟩
  by_contra! hsmall
  have he : ω.val = {s} := by
    ext i
    exact ⟨fun hi => mem_singleton.mpr (card_le_one.mp (by omega : ω.val.card ≤ 1) i hi s hs),
      fun hi => (mem_singleton.mp hi).symm ▸ hs⟩
  exact hne he

theorem shifted_competitive {s : S} {ω : Menu T.support} (hw : ω ∈ competitive T s) (z : ℝ) :
    payoff0 (shift T z) ω.val s = payoff0 T ω.val s := by
  have hne : ω.val ≠ {s} := by
    intro he
    have hc := ((mem_competitive T).1 hw).2
    simp [he] at hc
  simp [payoff0_singletonShift,hne]

theorem shifted_anchor (h : Assumptions T) (s : S) (z : ℝ) :
    payoff0 (shift T z) {s} s = anchor T s + z := by
  simpa only [ite_eq_left_iff, true_or, ite_true, anchor] using
    (payoff0_singletonShift T (fun _ => z) (⟨{s},h.singleton s⟩ : Menu T.support) s)

private theorem shifted_min (h : Assumptions T) (s : S) (z : ℝ) (hz : low T h s ≤ anchor T s + z) :
    payoffMin (shift T z) s = low T h s := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro ω hω
    rw [← shifted_competitive T hω z]
    exact payoffMin_le (shift T z) s (mem_menusFor.mpr ((mem_competitive T).1 hω).1)
  · apply Finset.le_inf'
    intro ω hω
    by_cases he : ω.val = {s}
    · rw [he, shifted_anchor T h]; exact hz
    · have hcomp := competitive_of_ne_singleton T (mem_menusFor.mp hω) he
      rw [shifted_competitive T hcomp z]
      exact inf'_le _ hcomp

/-- The conditional singleton share enforces the lower estimate in (D.7).
The competitive extrema omit the singleton. -/
theorem assessment_bounds (h : Assumptions T) (s : S) {z : ℝ} (hz : localCutoff T h s < z)
    (β : Sensitivity) (v : Valuation S) :
    low T h s < anchor T s + z ∧
    alpha T s * (anchor T s + z) + (1-alpha T s)*low T h s ≤ assessment (shift T z) β v s ∧
    high T h s < alpha T s * (anchor T s + z) + (1-alpha T s)*low T h s := by
  have hp := alpha_pos T h s
  have hc : high T h s - (1-alpha T s)*low T h s < (anchor T s+z)*alpha T s := by
    apply (div_lt_iff₀ hp).mp
    unfold localCutoff at hz
    linarith
  have hl : low T h s < anchor T s + z := by
    apply lt_of_mul_lt_mul_left (a := alpha T s) _ hp.le
    linarith only [hc, low_le_high T h s]
  have hb := primitiveLowerBound_le_assessment (shift T z) β v s (h.singleton s)
  unfold primitiveLowerBound at hb
  rw [shifted_min T h s z hl.le, shifted_anchor T h s z] at hb
  change low T h s + alpha T s * (anchor T s + z - low T h s) ≤ _ at hb
  exact ⟨hl,by linarith only [hb],by linarith only [hc]⟩

theorem displaced_le_high (h : Assumptions T) (s r : S) (hsr : s ≠ r) (z : ℝ)
    (β : Sensitivity) (v : Valuation S) (co : (pairMenus T s r).Nonempty) :
    displacedMean (shift T z) β v s r ≤ high T h s := by
  unfold displacedMean
  apply (div_le_iff₀ (displacedDenominator_pos (shift T z) β v s r co)).2
  rw [displacedDenominator, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω hω
  obtain ⟨hs,hr⟩ := (mem_pairMenus T s r).mp hω
  have hw := (mem_competitive T).2 ⟨hs,one_lt_card_iff.mpr ⟨s,r,hs,hr,hsr⟩⟩
  rw [shifted_competitive T hw z, mul_comm (high T h s)]
  exact mul_le_mul_of_nonneg_left (le_sup' (fun ν : Menu T.support => payoff0 T ν.val s) hw)
    (displacedWeight_pos (shift T z) β v ω).le

/-- Every distinct co-occurring pair has strictly negative covariance; a pair without
a common supported menu has covariance exactly zero. Sensitivity may be zero. -/
theorem covariance_signs (h : Assumptions T) {z : ℝ} (hz : covarianceCutoff T h < z)
    (β : Sensitivity) (v : Valuation S) (s r : S) (hsr : s ≠ r) :
    ((pairMenus T s r).Nonempty → payoffCrowdingCovariance (shift T z) β v s r < 0) ∧
    (¬(pairMenus T s r).Nonempty → payoffCrowdingCovariance (shift T z) β v s r = 0) := by
  refine ⟨fun co => ?_, payoffCrowdingCovariance_of_not_cooccurring (shift T z) β v s r⟩
  obtain ⟨_,hb,hu⟩ := assessment_bounds T h s ((localCutoff_le T h s).trans_lt hz) β v
  rw [payoffCrowdingCovariance_eq (shift T z) β v s r co]
  exact mul_neg_of_pos_of_neg (rivalExpectation_pos (shift T z) β v s r co)
    (sub_neg.mpr ((displaced_le_high T h s r hsr z β v co).trans_lt (hu.trans_le hb)))

end CQL.HighSingleton
