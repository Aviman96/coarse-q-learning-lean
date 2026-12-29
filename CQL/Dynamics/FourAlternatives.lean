module

public import CQL.Dynamics.TwoClassConvergence
public import CQL.Core.ObjectiveBenchmarks

/-! Corollary C.5, physical p. 69. The count is on actual alternatives in
positive-mass menus, and the original stationary implementation supplies the
conditional mean of a class having a single representative on that support. -/

@[expose] public section
noncomputable section

namespace CQL.ObjectiveModel
variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S)

/-- Homogeneity need only hold on alternatives that can be drawn. -/
theorem assessment_of_supported_class_mean (B : Finset A)
    (covers : ∀ ψ, 0 < D.mass ψ → ψ.val ⊆ B) {s : D.ActiveClass} {c : ℝ}
    (hc : ∀ a ∈ B, D.classOf a = s.val → D.mean a = c) (β : Sensitivity) (v : Valuation D.ActiveClass) :
    assessment D.reducedTree β v s = c := by
  have incidence (ω : Menu D.reducedTree.support) (hs : s ∈ ω.val) : payoff0 D.reducedTree ω.val s = c := by
    rw [payoff0_of_mem D.reducedTree ω.property hs]
    change (∑ ψ ∈ D.fiber ω.val, D.mass ψ * physicalMean D.implementation D.mean ψ s.val) / D.fiberMass ω.val = c
    apply (div_eq_iff ((D.mem_reducedSupport _).mp ω.property).ne').mpr
    rw [mul_comm c,fiberMass,Finset.sum_mul]
    refine Finset.sum_congr rfl fun ψ hψ => ?_
    rcases (D.mass_nonneg ψ).eq_or_lt with he | hp
    · simp [← he]
    · have hlabel : s ∈ D.classMenu ψ := (D.mem_fiber _ _).mp hψ ▸ hs
      have hm : physicalMean D.implementation D.mean ψ s.val = c := by
        calc
          _ = ∑ a ∈ representatives D.classOf ψ s.val, D.implementation.weight ψ s.val a * c :=
            Finset.sum_congr rfl fun a ha => congrArg (D.implementation.weight ψ s.val a * ·)
              (hc a (covers ψ hp (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2)
          _ = c := by rw [← Finset.sum_mul,D.implementation.sum_one ψ s.val ((D.mem_classMenu _ _).mp hlabel),one_mul]
      rw [hm]
  rw [assessment_eq_weightedSum]
  calc
    _ = ∑ ω ∈ menusFor D.reducedTree.support s, conditionalWeight D.reducedTree β v s ω * c :=
      Finset.sum_congr rfl fun ω hω => congrArg (conditionalWeight D.reducedTree β v s ω * ·)
        (incidence ω (mem_menusFor.mp hω))
    _ = c := by rw [← Finset.sum_mul,sum_conditionalWeight,one_mul]

private def repeatedLabel (B : Finset A) (s : D.ActiveClass) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ D.classOf a = s.val ∧ D.classOf b = s.val

private theorem unique_repeated_label (B : Finset A) (hB : B.card ≤ 4)
    (represented : ∀ s : D.ActiveClass, ∃ a ∈ B, D.classOf a = s.val)
    (hactive : 2 < Fintype.card D.ActiveClass) {s t : D.ActiveClass} (hne : s ≠ t)
    (hs : D.repeatedLabel B s) (ht : D.repeatedLabel B t) : False := by
  obtain ⟨u,hus,hut⟩ : ∃ u : D.ActiveClass, u ≠ s ∧ u ≠ t := by
    by_contra! h
    have sub : (Finset.univ : Finset D.ActiveClass) ⊆ {s,t} := by
      intro i _
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (h i)
    exact hactive.not_ge ((Finset.card_le_card sub).trans Finset.card_le_two)
  obtain ⟨a,ha,b,hb,hab,ea,eb⟩ := hs
  obtain ⟨c,hc,d,hd,hcd,ec,ed⟩ := ht
  obtain ⟨e,he,ee⟩ := represented u
  have hst' : s.val ≠ t.val := fun e => hne (Subtype.ext e)
  have hus' : u.val ≠ s.val := fun e => hus (Subtype.ext e)
  have hut' : u.val ≠ t.val := fun e => hut (Subtype.ext e)
  have n : a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e := by grind
  obtain ⟨hac,had,hae,hbc,hbd,hbe,hce,hde⟩ := n
  have sub : ({a,b,c,d,e} : Finset A) ⊆ B := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption
  have small := (Finset.card_le_card sub).trans hB
  simp [hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde] at small

/-- At most four alternatives suffice for both original flows to converge even
if the ambient objective model also lists alternatives of zero availability. -/
theorem pointConvergent_of_four_supported (B : Finset A) (hB : B.card ≤ 4)
    (covers : ∀ ψ, 0 < D.mass ψ → ψ.val ⊆ B) (β : Sensitivity) : PointConvergent D.reducedTree β := by
  by_cases small : Fintype.card D.ActiveClass ≤ 2
  · exact twoClass_pointConvergent _ β small
  have represented (s : D.ActiveClass) : ∃ a ∈ B, D.classOf a = s.val := by
    obtain ⟨ψ,hp,hs⟩ := (D.mem_activeLabels _).mp s.property
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hs
    exact ⟨a,covers ψ hp ha,he⟩
  have noRepeat (s : D.ActiveClass) (hn : ¬ D.repeatedLabel B s) :
      ∃ c : ℝ, ∀ v, assessment D.reducedTree β v s = c := by
    obtain ⟨a,ha,ea⟩ := represented s
    refine ⟨D.mean a,fun v => D.assessment_of_supported_class_mean B covers (fun b hb eb => ?_) β v⟩
    by_cases eq : b = a
    · exact congrArg D.mean eq
    · exact (hn ⟨b,hb,a,ha,eq,eb,ea⟩).elim
  apply oneClass_pointConvergent
  by_cases ex : ∃ s, D.repeatedLabel B s
  · obtain ⟨s,hs⟩ := ex
    exact ⟨s,fun t ht => noRepeat t (fun h => D.unique_repeated_label B hB represented (lt_of_not_ge small) ht.symm hs h)⟩
  · exact ⟨Classical.choice D.reducedTree.support.nonempty_class,fun t _ => noRepeat t (fun h => ex ⟨t,h⟩)⟩

/-- C.5.p3 on stationary objective trees with at most four physical alternatives. -/
theorem fourAlternatives_pointConvergent (h : Fintype.card A ≤ 4) (β : Sensitivity) : PointConvergent D.reducedTree β :=
  D.pointConvergent_of_four_supported Finset.univ h (fun ψ _ => Finset.subset_univ ψ.val) β

end CQL.ObjectiveModel
