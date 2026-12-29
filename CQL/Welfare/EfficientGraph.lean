module

public import CQL.Welfare.StrictLimits
public import Mathlib.Logic.Relation

/-!
# Efficient comparisons and menu welfare

Appendix F, Proposition F.1, equation (F.2), PDF pp. 96–97. An acyclic
comparison graph admits strict scores for the efficient selector, whose
pure profile then attains the menu benchmark in the common-score closure.
-/

@[expose] public section

noncomputable section

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The selected class uniquely maximizes the incidence payoff on each supported menu. -/
def UniqueBest (T : ReducedTree S) (b : Selector T.support) : Prop :=
  ∀ ω r, r ∈ ω.val → r ≠ (b ω).val → payoff0 T ω.val r < payoff0 T ω.val (b ω).val

/-- A menu witnesses an arrow from its selected class to any distinct available rival. -/
def EfficientEdge {H : MenuSupport S} (b : Selector H) (s t : S) : Prop :=
  ∃ ω : Menu H, (b ω).val = s ∧ t ∈ ω.val ∧ t ≠ s

/-- Absence of directed cycles, with reachability requiring at least one edge. -/
def ComparisonAcyclic (R : S → S → Prop) : Prop := ∀ s, ¬ Relation.TransGen R s s

/-- The vertex itself and the vertices reachable from it. -/
def comparisonDescendants (R : S → S → Prop) (s : S) : Finset S := by
  classical exact Finset.univ.filter (Relation.ReflTransGen R s)

omit [DecidableEq S] in
@[simp] theorem mem_comparisonDescendants {R : S → S → Prop} {s t : S} :
    t ∈ comparisonDescendants R s ↔ Relation.ReflTransGen R s t := by
  classical simp [comparisonDescendants]

omit [DecidableEq S] in
/-- An edge in a finite acyclic graph strictly reduces the set of descendants. -/
theorem comparisonDescendants_ssubset {R : S → S → Prop} (h : ComparisonAcyclic R)
    {s t : S} (hst : R s t) : comparisonDescendants R t ⊂ comparisonDescendants R s := by
  apply (Finset.ssubset_iff_of_subset (fun x hx =>
    mem_comparisonDescendants.mpr ((mem_comparisonDescendants.mp hx).head hst))).2
  exact ⟨s, mem_comparisonDescendants.mpr .refl,
    fun hs => h s (Relation.TransGen.head' hst (mem_comparisonDescendants.mp hs))⟩

/-- Descendant counts supply a single strict valuation for all the prescribed comparisons. -/
theorem exists_strictScore_of_acyclic {H : MenuSupport S} (b : Selector H)
    (h : ComparisonAcyclic (EfficientEdge b)) : ∃ v, IsStrictSelector H v b := by
  refine ⟨fun s => ((comparisonDescendants (EfficientEdge b) s).card : ℝ), ?_⟩
  intro ω r hr hne
  have hedge : EfficientEdge b (b ω).val r := ⟨ω, rfl, hr, hne⟩
  exact Nat.cast_lt.mpr (Finset.card_lt_card (comparisonDescendants_ssubset h hedge))

/-- The informed value with an independent maximizing class choice on every reduced menu. -/
def menuWelfare (T : ReducedTree S) : ℝ :=
  ∑ ω : Menu T.support, T.parameters.mass ω * menuMax T.support (payoff0 T ω.val) ω

theorem UniqueBest.menuMax_eq {T : ReducedTree S} {b : Selector T.support} (hb : UniqueBest T b)
    (ω : Menu T.support) : menuMax T.support (payoff0 T ω.val) ω = payoff0 T ω.val (b ω).val := by
  apply le_antisymm _ (le_menuMax _ _ _ (b ω).property)
  apply (menuMax_le_iff _ _ _ _).2
  intro r hr
  by_cases he : r = (b ω).val
  · exact (congrArg (payoff0 T ω.val) he).le
  · exact (hb ω r hr he).le

/-- Expected loss from the menu maximum in a single row of an arbitrary feasible policy. -/
def menuShortfall (T : ReducedTree S) (q : ChoiceProfile T.support) (ω : Menu T.support) : ℝ :=
  ∑ s ∈ ω.val, q.val ω s * (menuMax T.support (payoff0 T ω.val) ω - payoff0 T ω.val s)

theorem menuShortfall_nonneg (T : ReducedTree S) (q : ChoiceProfile T.support) (ω : Menu T.support) :
    0 ≤ menuShortfall T q ω :=
  Finset.sum_nonneg fun s hs => mul_nonneg (q.nonneg ω s) (sub_nonneg.mpr (le_menuMax _ _ _ hs))

theorem menuWelfare_sub_welfare (T : ReducedTree S) (q : ChoiceProfile T.support) :
    menuWelfare T - welfare T q = ∑ ω, T.parameters.mass ω * menuShortfall T q ω := by
  rw [menuWelfare, welfare, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [menuShortfall, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_row, one_mul]

theorem welfare_le_menuWelfare (T : ReducedTree S) (q : ChoiceProfile T.support) :
    welfare T q ≤ menuWelfare T := by
  apply sub_nonneg.mp
  rw [menuWelfare_sub_welfare]
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (T.parameters.mass_pos ω).le (menuShortfall_nonneg _ _ _)

theorem welfare_pureProfile (T : ReducedTree S) (b : Selector T.support) :
    welfare T (pureProfile b) = ∑ ω, T.parameters.mass ω * payoff0 T ω.val (b ω).val := by
  simp [welfare, ite_mul, (b _).property]

/-- A strict common score selecting the unique payoff maximizers attains menu welfare in the closure. -/
theorem coarseWelfare_eq_menuWelfare_of_strictScore {T : ReducedTree S} {b : Selector T.support}
    (hb : UniqueBest T b) {v : Valuation S} (hv : IsStrictSelector T.support v b) :
    coarseWelfare T = menuWelfare T := by
  have hmax := isGreatest_coarseWelfare T
  obtain ⟨q, _, hq⟩ := hmax.1
  refine le_antisymm (hq ▸ welfare_le_menuWelfare T q) ?_
  have he : welfare T (pureProfile b) = menuWelfare T := by
    simp only [welfare_pureProfile, menuWelfare, hb.menuMax_eq]
  exact he ▸ hmax.2 (Set.mem_image_of_mem _ hv.pureProfile_mem_commonScoreClosure)

/-- Acyclic direction of (F.2), using the actual closure-defined oracle. -/
theorem coarseWelfare_eq_menuWelfare_of_acyclic {T : ReducedTree S} {b : Selector T.support}
    (hb : UniqueBest T b) (h : ComparisonAcyclic (EfficientEdge b)) : coarseWelfare T = menuWelfare T := by
  obtain ⟨v, hv⟩ := exists_strictScore_of_acyclic b h
  exact coarseWelfare_eq_menuWelfare_of_strictScore hb hv

end CQL
