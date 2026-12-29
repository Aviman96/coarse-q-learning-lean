module

public import CQL.StandingModel.Kernel

/-!
# A second physical representative at fixed scores

Work in the union of the two alternative sets. A fresh representative
can be given an unused name before enlarging the displayed menu.
-/

@[expose] public section
noncomputable section
namespace CQL.StandingModel

open Set Filter
open scoped Topology

variable {A S : Type*} [DecidableEq A] [DecidableEq S] {ρ : A → S}
  {ψ : PhysicalMenu A} {a b : A}

def addCopy (ψ : PhysicalMenu A) (b : A) : PhysicalMenu A :=
  ⟨insert b ψ.val,Finset.insert_nonempty ..⟩

theorem same_menu (ha : a ∈ ψ.val) (he : ρ b = ρ a) :
    (addCopy ψ b).val.image ρ = ψ.val.image ρ := by
  rw [addCopy,Finset.image_insert,he,Finset.insert_eq_of_mem (Finset.mem_image_of_mem ρ ha)]

theorem duplicate (ha : a ∈ ψ.val) (he : ρ b = ρ a) (β : Sensitivity) (v : Valuation S)
    (K : WithinClassKernel ρ) (s : S) :
    logit β v ((addCopy ψ b).val.image ρ) s = logit β v (ψ.val.image ρ) s ∧
    (∑ i ∈ representatives ρ (addCopy ψ b) s, chosen K β v (addCopy ψ b) i) =
      ∑ i ∈ representatives ρ ψ s, chosen K β v ψ i := by
  rw [class_total,class_total,same_menu ha he]
  exact ⟨rfl,rfl⟩

theorem uniform_split (ha : a ∈ ψ.val) (hb : b ∉ ψ.val) (he : ρ b = ρ a)
    (β : Sensitivity) (v : Valuation S) :
    let ψ' := addCopy ψ b
    (∀ i ∈ representatives ρ ψ' (ρ a),
      chosen (uniformKernel ρ) β v ψ' i =
        logit β v (ψ.val.image ρ) (ρ a) / ((representatives ρ ψ (ρ a)).card + 1:ℝ)) ∧
    ∀ i ∈ ψ.val, ρ i ≠ ρ a →
      chosen (uniformKernel ρ) β v ψ' i = chosen (uniformKernel ρ) β v ψ i := by
  intro ψ'
  have hr : representatives ρ ψ' (ρ a) = insert b (representatives ρ ψ (ρ a)) := by
    simp [ψ',addCopy,representatives,Finset.filter_insert,he]
  have hn : b ∉ representatives ρ ψ (ρ a) := fun h => hb (Finset.mem_filter.mp h).1
  constructor
  · intro i hi
    obtain ⟨hx,hc⟩ := Finset.mem_filter.mp hi
    rw [uniform_choice ρ β v hx,hc,hr,Finset.card_insert_of_notMem hn,
      Nat.cast_add,Nat.cast_one,same_menu ha he]
  intro i hi hd
  have hx : i ∈ ψ'.val := Finset.mem_insert_of_mem hi
  have hk : representatives ρ ψ' (ρ i) = representatives ρ ψ (ρ i) := by
    simp [ψ',addCopy,representatives,Finset.filter_insert,he,Ne.symm hd]
  rw [uniform_choice ρ β v hx,uniform_choice ρ β v hi,hk,same_menu ha he]

end CQL.StandingModel
