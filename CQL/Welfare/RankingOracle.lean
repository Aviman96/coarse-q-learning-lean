module

public import CQL.Welfare.FeasibleScores
public import CQL.Welfare.PlackettLuce
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FunProp

/-!
# The informed common-score ranking oracle

Proposition F.1, PDF pp. 96–97, and main Proposition 3, PDF pp. 28–29.
The distribution on strict class rankings is common to all menus. Passing
to the logit closure leaves the ranking-mixture upper bound intact.
-/

@[expose] public section

noncomputable section

namespace CQL

open Set

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The probability of each class on each supported menu under a ranking mixture. -/
def rankingAverage (H : MenuSupport S) (μ : ClassRanking S → ℝ) : RawProfile H :=
  fun ω s => ∑ r, μ r * (pureProfile (rankingSelector H r)).val ω s

/-- One ex ante distribution on total rankings implements all the policy coordinates. -/
def RankingMixture {H : MenuSupport S} (q : ChoiceProfile H) (μ : ClassRanking S → ℝ) : Prop :=
  ((∀ r, 0 ≤ μ r) ∧ ∑ r, μ r = 1) ∧ q.val = rankingAverage H μ

/-- Every ranking becomes its deterministic policy in the high-sensitivity limit. -/
theorem rankingProfile_mem_commonScoreClosure (H : MenuSupport S) (r : ClassRanking S) :
    pureProfile (rankingSelector H r) ∈ commonScoreClosure H := by
  apply IsStrictSelector.pureProfile_mem_commonScoreClosure (v := fun s => (r s).val)
  intro ω s hs hne
  have hlt : r s < r (rankingSelector H r ω).val :=
    lt_of_le_of_ne (rankingSelector_max H r ω s hs) (fun h => hne (r.injective h))
  exact Nat.cast_lt.mpr hlt

/-- Every finite-sensitivity logit has a single simultaneous Plackett–Luce implementation. -/
theorem logitProfile_rankingMixture (H : MenuSupport S) (β : Sensitivity) (v : Valuation S) :
    RankingMixture (logitProfile H β v) (plackettLuceWeight (fun s => Real.exp ((β : ℝ) * v s))) := by
  let w (s : S) := Real.exp ((β : ℝ) * v s)
  have hw (s : S) : 0 < w s := Real.exp_pos _
  refine ⟨⟨fun r => (plackettLuceWeight_pos w hw r).le, sum_plackettLuceWeight w hw⟩, ?_⟩
  funext ω s
  exact (plackettLuce_marginal H w hw ω s).symm

/-- F.1: taking the closure still yields a single distribution on all strict rankings. -/
theorem exists_rankingMixture_of_mem_commonScoreClosure {H : MenuSupport S} {q : ChoiceProfile H}
    (hq : q ∈ commonScoreClosure H) : ∃ μ, RankingMixture q μ := by
  have hc : Continuous (rankingAverage H) := by
    apply continuous_pi
    intro ω
    apply continuous_pi
    intro s
    exact continuous_finsetSum _ fun r _ => (continuous_apply r).mul_const _
  let weights : Set (ClassRanking S → ℝ) := {μ | (∀ r, 0 ≤ μ r) ∧ ∑ r, μ r = 1}
  have hweights : weights = range (fun t : Convexity.StdSimplex ℝ (ClassRanking S) =>
      (t.weights : ClassRanking S → ℝ)) := by
    ext μ
    simp [weights, Convexity.StdSimplex.range_toFun_comp_weights]
  have komp : IsCompact weights := by
    rw [hweights]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous
  have closed : IsClosed ((Subtype.val : ChoiceProfile H → RawProfile H) ⁻¹'
      (rankingAverage H '' weights)) :=
    (komp.image hc).isClosed.preimage continuous_subtype_val
  obtain ⟨μ, hμ, he⟩ := closure_minimal (s := range (logitProfile H 1)) (t := _)
    (fun q ⟨v, h⟩ => h ▸ ⟨_, (logitProfile_rankingMixture H 1 v).1, (logitProfile_rankingMixture H 1 v).2.symm⟩)
    closed hq
  exact ⟨μ, hμ, he.symm⟩

/-- The incidence-payoff expression for the value of one strict ranking. -/
def rankingWelfare (T : ReducedTree S) (r : ClassRanking S) : ℝ :=
  ∑ ω : Menu T.support, T.parameters.mass ω * payoff0 T ω.val (rankingSelector T.support r ω).val

theorem welfare_rankingProfile (T : ReducedTree S) (r : ClassRanking S) :
    welfare T (pureProfile (rankingSelector T.support r)) = rankingWelfare T r := welfare_pureProfile _ _

/-- Welfare is linear even for mixtures that lie outside the common-score closure. -/
theorem RankingMixture.welfare_eq {T : ReducedTree S} {q : ChoiceProfile T.support}
    {μ : ClassRanking S → ℝ} (h : RankingMixture q μ) :
    welfare T q = ∑ r, μ r * rankingWelfare T r := by
  unfold welfare
  rw [h.2]
  simp only [rankingAverage, Finset.sum_mul]
  calc
    _ = ∑ ω : Menu T.support, ∑ r : ClassRanking S,
        μ r * (T.parameters.mass ω * ∑ s ∈ ω.val,
          (pureProfile (rankingSelector T.support r)).val ω s * payoff0 T ω.val s) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [mul_assoc, ← Finset.mul_sum]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.mul_sum]
      exact congrArg (μ r * ·) (welfare_rankingProfile T r)

/-- Further randomization over rankings cannot improve the actual common-score benchmark. -/
theorem RankingMixture.welfare_le_coarse {T : ReducedTree S} {q : ChoiceProfile T.support}
    {μ : ClassRanking S → ℝ} (h : RankingMixture q μ) : welfare T q ≤ coarseWelfare T := by
  rw [h.welfare_eq]
  calc
    _ ≤ ∑ r, μ r * coarseWelfare T := Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left ((welfare_rankingProfile T r) ▸
        (isGreatest_coarseWelfare T).2 (mem_image_of_mem _ (rankingProfile_mem_commonScoreClosure _ r))) (h.1.1 r)
    _ = _ := by rw [← Finset.sum_mul, h.1.2, one_mul]

/-- F.1 (F.1), Main Proposition 3: a strict ranking achieves the full logit-closure optimum. -/
theorem isGreatest_rankingWelfare (T : ReducedTree S) :
    IsGreatest (range (rankingWelfare T)) (coarseWelfare T) := by
  have hmax := isGreatest_coarseWelfare T
  have hrank (r : ClassRanking S) : rankingWelfare T r ≤ coarseWelfare T :=
    (welfare_rankingProfile T r) ▸ hmax.2 (mem_image_of_mem _ (rankingProfile_mem_commonScoreClosure _ r))
  refine ⟨?_, fun _ ⟨r, hr⟩ => hr ▸ hrank r⟩
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (ClassRanking S)) (rankingWelfare T)
    ⟨Fintype.equivFin S, Finset.mem_univ _⟩
  obtain ⟨q, hq, he⟩ := hmax.1
  obtain ⟨μ, hμ⟩ := exists_rankingMixture_of_mem_commonScoreClosure hq
  refine ⟨r, le_antisymm (hrank r) ?_⟩
  rw [← he, hμ.welfare_eq]
  calc
    _ ≤ ∑ j, μ j * rankingWelfare T r := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hr _ (Finset.mem_univ _)) (hμ.1.1 _)
    _ = _ := by rw [← Finset.sum_mul, hμ.1.2, one_mul]

/-- Unique payoff winners force the implemented selector of any efficient ranking menu by menu. -/
theorem UniqueBest.rankingSelector_eq_of_welfare {T : ReducedTree S} {b : Selector T.support}
    (hb : UniqueBest T b) {r : ClassRanking S} (hr : rankingWelfare T r = menuWelfare T) :
    rankingSelector T.support r = b := by
  let a := rankingSelector T.support r
  have hn (ω : Menu T.support) : 0 ≤ T.parameters.mass ω *
      (menuMax T.support (payoff0 T ω.val) ω - payoff0 T ω.val (a ω).val) :=
    mul_nonneg (T.parameters.mass_pos ω).le (sub_nonneg.mpr (le_menuMax _ _ _ (a ω).property))
  have he : ∑ ω : Menu T.support, T.parameters.mass ω * (menuMax T.support (payoff0 T ω.val) ω -
      payoff0 T ω.val (a ω).val) = 0 := by
    simpa only [menuWelfare, rankingWelfare, a, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hr.symm
  funext ω
  apply Subtype.ext
  by_contra hne
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hn ω)).mp he ω (Finset.mem_univ _)
  have hpos := mul_pos (T.parameters.mass_pos ω) (sub_pos.mpr (hb ω _ (a ω).property hne))
  rw [hb.menuMax_eq] at hz
  exact hpos.ne' hz

/-- F.1 (F.2), Main Proposition 3: menu efficiency is equivalent to acyclicity when
there is a unique payoff-maximizing class on each supported menu. -/
theorem coarseWelfare_eq_menuWelfare_iff {T : ReducedTree S} {b : Selector T.support}
    (hb : UniqueBest T b) : coarseWelfare T = menuWelfare T ↔ ComparisonAcyclic (EfficientEdge b) := by
  refine ⟨?_, coarseWelfare_eq_menuWelfare_of_acyclic hb⟩
  intro he
  obtain ⟨r, hr⟩ := (isGreatest_rankingWelfare T).1
  rw [← hb.rankingSelector_eq_of_welfare (hr.trans he)]
  have hs : ∀ s t, EfficientEdge (rankingSelector T.support r) s t → (r t).val < ((r s).val : ℝ) := by
    rintro _ t ⟨ω, rfl, ht, hne⟩
    exact Nat.cast_lt.mpr (show r t < _ from lt_of_le_of_ne (rankingSelector_max _ r ω t ht) (fun h => hne (r.injective h)))
  exact fun s h => (lt_irrefl _) (score_lt_of_transGen hs h)

end CQL
