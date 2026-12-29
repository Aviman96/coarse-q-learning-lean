module

public import CQL.Welfare.EfficientGraph
import Mathlib.Tactic.Linarith

/-!
# Efficient comparisons inside closed score intervals

Appendix F, Proposition F.2 (F.5), PDF p. 98. Nontrivial reachability is
`Relation.TransGen`. Descendant counts supply a decreasing integer height,
so their differences give an additive replacement for longest path lengths.
-/

@[expose] public section

noncomputable section

namespace CQL

open Filter Set
open scoped Topology

variable {S : Type*} [Fintype S]

omit [Fintype S] in
/-- A score falling strictly on every edge falls along every nontrivial directed path. -/
theorem score_lt_of_transGen {R : S → S → Prop} {v : S → ℝ}
    (hv : ∀ s t, R s t → v t < v s) {s t : S} (hst : Relation.TransGen R s t) : v t < v s := by
  induction hst with
  | single h => exact hv _ _ h
  | tail _ h ih => exact (hv _ _ h).trans ih

/-- Choose one positive separation for all edges while remaining in arbitrary closed intervals. -/
theorem exists_uniformScoreMargin {R : S → S → Prop} {lo hi : S → ℝ} (hb : ∀ s, lo s ≤ hi s)
    (ha : ComparisonAcyclic R) (hp : ∀ s t, Relation.TransGen R s t → lo t < hi s) :
    ∃ (ε : ℝ) (v : S → ℝ), 0 < ε ∧ (∀ s, v s ∈ Icc (lo s) (hi s)) ∧
      ∀ s t, R s t → v t + ε ≤ v s := by
  classical
  let d (s : S) : ℝ := (comparisonDescendants R s).card
  have small (s t : S) : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      Relation.TransGen R s t → lo t + ε * (d s - d t) < hi s := by
    by_cases h : Relation.TransGen R s t
    · have hcont : Continuous fun ε : ℝ => lo t + ε * (d s - d t) :=
        continuous_const.add (continuous_id.mul_const _)
      exact (hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hp s t h)).mono
        fun _ hlt _ => hlt
    · exact .of_forall fun _ hst => (h hst).elim
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ s t, Relation.TransGen R s t →
      lo t + ε * (d s - d t) < hi s :=
    (eventually_all.mpr fun s => eventually_all.mpr (small s)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hbound⟩ := (hpos.and hsmall).exists
  change 0 < ε at hε
  let f (s t : S) := lo t + ε * (d s - d t)
  have nonempty (s : S) : (comparisonDescendants R s).Nonempty :=
    ⟨s, mem_comparisonDescendants.mpr .refl⟩
  let v (s : S) := (comparisonDescendants R s).sup' (nonempty s) (f s)
  refine ⟨ε, v, hε, fun s => ⟨?_, ?_⟩, ?_⟩
  · simpa only [f, v, sub_self, mul_zero, add_zero] using Finset.le_sup' (s := comparisonDescendants R s) (f := f s)
      (mem_comparisonDescendants.mpr (Relation.ReflTransGen.refl : Relation.ReflTransGen R s s))
  · apply (Finset.sup'_le_iff _ _).mpr
    intro t ht
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp (mem_comparisonDescendants.mp ht) with rfl | hst
    · simpa [f] using hb _
    · exact (hbound s t hst).le
  · intro s t hst
    obtain ⟨u, hu, he⟩ := (comparisonDescendants R t).exists_mem_eq_sup' (nonempty t) (f t)
    have hsub := comparisonDescendants_ssubset ha hst
    have hcard : (comparisonDescendants R t).card + 1 ≤ (comparisonDescendants R s).card :=
      Finset.card_lt_card hsub
    have hd : d t + 1 ≤ d s := by dsimp only [d]; exact_mod_cast hcard
    have hsu : f s u ≤ v s := Finset.le_sup' (f := f s) (hsub.subset hu)
    change (comparisonDescendants R t).sup' (nonempty t) (f t) + ε ≤ v s
    rw [he]
    apply le_trans _ hsu
    dsimp only [f]
    linarith [mul_le_mul_of_nonneg_left hd hε.le]

/-- Strict feasibility for a finite directed graph and a product of closed real intervals. -/
theorem exists_intervalScore_iff {R : S → S → Prop} {lo hi : S → ℝ} (hb : ∀ s, lo s ≤ hi s) :
    (∃ v : S → ℝ, (∀ s, v s ∈ Icc (lo s) (hi s)) ∧ ∀ s t, R s t → v t < v s) ↔
      ComparisonAcyclic R ∧ ∀ s t, Relation.TransGen R s t → lo t < hi s := by
  constructor
  · rintro ⟨v, hbox, hv⟩
    exact ⟨fun s h => (lt_irrefl (v s)) (score_lt_of_transGen hv h),
      fun s t h => (hbox t).1.trans_lt ((score_lt_of_transGen hv h).trans_le (hbox s).2)⟩
  · rintro ⟨ha, hp⟩
    obtain ⟨ε, v, hε, hbox, he⟩ := exists_uniformScoreMargin hb ha hp
    exact ⟨v, hbox, fun s t h => (lt_add_of_pos_right _ hε).trans_le (he s t h)⟩

variable [DecidableEq S]

/-- A strict selector imposes exactly the edge inequalities of its comparison graph. -/
theorem isStrictSelector_iff_edge {H : MenuSupport S} {b : Selector H} {v : Valuation S} :
    IsStrictSelector H v b ↔ ∀ s t, EfficientEdge b s t → v t < v s := by
  constructor
  · rintro h _ t ⟨ω, rfl, ht, hne⟩
    exact h ω t ht hne
  · exact fun h ω t ht hne => h _ t ⟨ω, rfl, ht, hne⟩

/-- With scores held fixed, increasing logit sensitivity converges to a prescribed pure
selector exactly when every designated winner strictly outranks its menu rivals. -/
theorem isStrictSelector_iff_tendsto_logitProfile {H : MenuSupport S} (v : Valuation S) (b : Selector H) :
    IsStrictSelector H v b ↔ Tendsto (fun β : Sensitivity => logitProfile H β v) atTop (𝓝 (pureProfile b)) := by
  refine ⟨IsStrictSelector.tendsto_logitProfile, ?_⟩
  intro h ω t ht hne
  have hc (x : S) : Tendsto (fun β : Sensitivity => logit β v ω.val x) atTop (𝓝 ((pureProfile b).val ω x)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_subtype_rng.mp h) ω) x
  have hlt : (pureProfile b).val ω t < (pureProfile b).val ω (b ω).val := by simp [hne]
  obtain ⟨β, hβ⟩ := ((hc t).eventually_lt (hc (b ω).val) hlt).exists
  rw [logit_of_mem β v ht, logit_of_mem β v (b ω).property] at hβ
  by_contra! hrev
  exact hβ.not_ge (div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrev β.property)) (denom_pos β v ⟨t, ht⟩).le)

/-- Both directions of Proposition F.2. The same characterization in fact holds for any
prescribed selector, so taking the unique incidence-payoff maximizers gives the source statement. -/
theorem exists_strictScore_mem_payoffBox_iff (T : ReducedTree S) (b : Selector T.support) :
    (∃ v ∈ payoffBox T, IsStrictSelector T.support v b) ↔ ComparisonAcyclic (EfficientEdge b) ∧
      ∀ s t, Relation.TransGen (EfficientEdge b) s t → payoffMin T t < payoffMax T s := by
  rw [← exists_intervalScore_iff (fun s => payoffMin_le_max T s)]
  refine exists_congr fun v => ?_
  rw [isStrictSelector_iff_edge]
  exact and_congr_left fun _ => ⟨fun h s => ⟨h.1 s, h.2 s⟩, fun h => ⟨fun s => (h s).1, fun s => (h s).2⟩⟩

end CQL
