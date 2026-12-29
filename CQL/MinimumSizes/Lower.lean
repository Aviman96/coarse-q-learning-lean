module

public import CQL.Probability.CyclingBounds

/-!
# Counting alternatives on the positive support

The argument from CQL.Dynamics.FourAlternatives is made explicit at
the level of the partition. Two different labels each represented by
two distinct available alternatives already require five available
alternatives once a third label is active.
-/

@[expose] public section
noncomputable section
namespace CQL.MinimumSizes

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S)

def Multiple (s : D.ActiveClass) : Prop :=
  ∃ a ∈ D.availableAlternatives, ∃ b ∈ D.availableAlternatives,
    a ≠ b ∧ D.classOf a = s.val ∧ D.classOf b = s.val

theorem represented (s : D.ActiveClass) :
    ∃ a ∈ D.availableAlternatives, D.classOf a = s.val := by
  obtain ⟨ψ,hp,hs⟩ := (D.mem_activeLabels _).mp s.property
  obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hs
  exact ⟨a,D.subset_availableAlternatives ψ hp ha,he⟩

theorem at_most_one (hB : D.availableAlternatives.card ≤ 4)
    (hactive : 2 < Fintype.card D.ActiveClass) :
    {s : D.ActiveClass | Multiple D s}.Subsingleton := by
  intro s hs t ht
  by_contra hne
  change Multiple D s at hs
  change Multiple D t at ht
  obtain ⟨u,hus,hut⟩ : ∃ u : D.ActiveClass, u ≠ s ∧ u ≠ t := by
    by_contra! h
    have sub : (Finset.univ : Finset D.ActiveClass) ⊆ {s,t} := by
      intro i _
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (h i)
    exact hactive.not_ge ((Finset.card_le_card sub).trans Finset.card_le_two)
  obtain ⟨a,ha,b,hb,hab,ea,eb⟩ := hs
  obtain ⟨c,hc,d,hd,hcd,ec,ed⟩ := ht
  obtain ⟨e,he,ee⟩ := represented D u
  have hst' : s.val ≠ t.val := fun e => hne (Subtype.ext e)
  have hus' : u.val ≠ s.val := fun e => hus (Subtype.ext e)
  have hut' : u.val ≠ t.val := fun e => hut (Subtype.ext e)
  have n : a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e := by grind
  obtain ⟨hac,had,hae,hbc,hbd,hbe,hce,hde⟩ := n
  have sub : ({a,b,c,d,e} : Finset A) ⊆ D.availableAlternatives := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption
  have small := (Finset.card_le_card sub).trans hB
  simp [hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde] at small

theorem constant_other (hB : D.availableAlternatives.card ≤ 4)
    (hactive : 2 < Fintype.card D.ActiveClass) :
    ∃ j : D.ActiveClass, ∀ i ≠ j, ∃ c : ℝ, ∀ β v, assessment D.reducedTree β v i = c := by
  have hn : ∃ j : D.ActiveClass, ∀ i ≠ j, ¬ Multiple D i := by
    by_cases h : ∃ j, Multiple D j
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun i hi hm => hi (at_most_one D hB hactive hm hj)⟩
    · exact ⟨Classical.choice D.reducedTree.support.nonempty_class,
        fun i _ hm => h ⟨i,hm⟩⟩
  obtain ⟨j,hj⟩ := hn
  refine ⟨j,?_⟩
  intro i hi
  obtain ⟨a,ha,ea⟩ := represented D i
  refine ⟨D.mean a,fun β v => D.assessment_of_supported_class_mean _
    D.subset_availableAlternatives (fun b hb eb => ?_) β v⟩
  exact congrArg D.mean (Classical.byContradiction fun hne => hj i hi ⟨b,hb,a,ha,hne,eb,ea⟩)

end CQL.MinimumSizes
