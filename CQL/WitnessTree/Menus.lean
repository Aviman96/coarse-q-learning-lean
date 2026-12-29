module

public import CQL.Core.ReducedTree
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The eighteen classes and fifteen menus of Appendix B

A menu is identified by its unique auxiliary label. The auxiliary
index is zero based in Lean, so the corresponding real label is j+1.
-/

@[expose] public section
noncomputable section
namespace CQL.WitnessTree

abbrev Key := Fin 5 × Fin 3
abbrev Label := Fin 3 ⊕ Key

def group : Fin 5 → Finset (Fin 3) := ![{0},{1},{2},{0,1},{0,2}]

def items (a : Key) : Finset Label :=
  insert (.inr a) ((group a.1).image Sum.inl)

@[simp] theorem aux_mem (a b : Key) :
    (Sum.inr b : Label) ∈ items a ↔ b = a := by
  simp [items]

@[simp] theorem main_mem (a : Key) (i : Fin 3) :
    (Sum.inl i : Label) ∈ items a ↔ i ∈ group a.1 := by
  simp [items]

theorem injective : Function.Injective items := by
  intro a b h
  apply (aux_mem b a).mp
  rw [← h]
  simp

def support : MenuSupport Label where
  menus := Finset.univ.image items
  support_ne := ⟨items (0,0),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  menu_ne := by
    intro ω h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨.inr a,by simp⟩
  covers := by
    rintro (i|a)
    · refine ⟨items (i.castLE (by decide),0),Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
      rw [main_mem]
      fin_cases i <;> decide
    · exact ⟨items a,Finset.mem_image_of_mem _ (Finset.mem_univ _),by simp⟩

def menu (a : Key) : Menu support :=
  ⟨items a,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem menu_bijective : Function.Bijective menu := by
  constructor
  · intro a b h
    exact injective (congrArg Subtype.val h)
  · rintro ⟨m,hm⟩
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨a,rfl⟩

def menus : Key ≃ Menu support := Equiv.ofBijective _ menu_bijective

theorem sizes : Fintype.card Label = 18 ∧ Fintype.card (Menu support) = 15 := by
  rw [← Fintype.card_congr menus]
  simp [Label,Key,Fintype.card_sum,Fintype.card_prod]

theorem aux_unique (a : Key) : menusFor support (.inr a) = {menu a} := by
  ext ω
  obtain ⟨b,rfl⟩ := menu_bijective.2 ω
  rw [mem_menusFor,Finset.mem_singleton,menu_bijective.1.eq_iff]
  exact (aux_mem b a).trans eq_comm

end CQL.WitnessTree
