module

public import CQL.Equilibrium.SingletonHitting

/-! December 24, p. 23. With singleton support and some competition,
the two-class tree attains both elementary bounds. -/
@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open Finset
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem hitting_nonempty (h : Assumptions T) {H : Finset S}
    (mem : H ∈ hittingFamily T) : H.Nonempty := by
  obtain ⟨ω,hω⟩ := competitiveRows_nonempty T h
  obtain ⟨i,_,hi⟩ := ((mem_hittingFamily T).mp mem).1 ω (mem_filter.mp hω).2
  exact ⟨i,hi⟩

theorem two_class_sharp (h : Assumptions T) (two : Fintype.card S = 2) :
    (hittingFamily T).card = 2 ∧ ∀ H ∈ hittingFamily T, H.card = 1 := by
  obtain ⟨ω,hω⟩ := competitiveRows_nonempty T h
  have full : ω.val = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,two]; exact (mem_filter.mp hω).2)
  have binary (i j : S) (ne : i ≠ j) : {i,j} ∈ T.support.menus := by
    have e : ({i,j} : Finset S) = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,card_pair ne,two])
    rw [e,← full]
    exact ω.property
  refine ⟨(binary_hitting_count T binary).trans two,?_⟩
  rw [binary_hittingFamily T binary]
  intro H hH
  obtain ⟨p,_,rfl⟩ := mem_image.mp hH
  rw [card_erase_of_mem (mem_univ p),card_univ,two]

end CQL.HighSingleton
