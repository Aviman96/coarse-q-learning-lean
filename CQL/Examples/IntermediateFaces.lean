module

public import CQL.Examples.IntermediatePerturbation

/-!
# The four incident menus of a class in the seven-menu example

No tie-breaking rule is imposed. A strictly lower valuation receives no
choices in a shared row. The two remaining free shares stay in [0,1].
-/

@[expose] public section
noncomputable section
namespace CQL.IntermediateSingleton

def unitRow (s : Fin 3) : Menu support := ⟨{s},singleton_supported s⟩
def paired (s r : Fin 3) : Menu support := ⟨{s,r},binary_supported s r⟩
def wholeRow : Menu support := ⟨Finset.univ,(mem_support _).mpr Finset.univ_nonempty⟩

private theorem rows : ∀ s j k : Fin 3, s ≠ j → s ≠ k → j ≠ k →
    menusFor support s = {unitRow s, paired s j, paired s k, wholeRow} ∧
    unitRow s ∉ ({paired s j,paired s k,wholeRow} : Finset (Menu support)) ∧
    paired s j ∉ ({paired s k,wholeRow} : Finset (Menu support)) ∧
    paired s k ∉ ({wholeRow} : Finset (Menu support)) := by decide

theorem unit_choice (q : ChoiceProfile support) (s : Fin 3) : q.val (unitRow s) s = 1 := by
  simpa only [unitRow,Finset.sum_singleton] using q.sum_row (unitRow s)

theorem signed_center (q : ChoiceProfile support) (c : ℝ) {s j k : Fin 3}
    (hsj : s ≠ j) (hsk : s ≠ k) (hjk : j ≠ k) :
    61 * signed tree.parameters q s c =
      10 * (1 - c) - 10 * c * (q.val (paired s j) s + q.val (paired s k) s) +
        (2 - c) * q.val wholeRow s := by
  obtain ⟨he,h₁,h₂,h₃⟩ := rows s j k hsj hsk hjk
  change 61 * ((∑ u ∈ menusFor support s, tree.parameters.mass u * q.val u s * payoff0 tree u.val s)
    - c * ∑ u ∈ menusFor support s, tree.parameters.mass u * q.val u s) = _
  have mass₁ : tree.parameters.mass (unitRow s) = 10 / 61 := by
    rw [isCenter_tree.2.1 (unitRow s)]
    norm_num [unitRow]
  have mass₂ (r : Fin 3) (hr : s ≠ r) : tree.parameters.mass (paired s r) = 10 / 61 := by
    rw [isCenter_tree.2.1 (paired s r)]
    norm_num [paired,hr]
  have mass₃ : tree.parameters.mass wholeRow = 1 / 61 := by
    rw [isCenter_tree.2.1 wholeRow]
    norm_num [wholeRow]
  have pay₃ : payoff0 tree wholeRow.val s = 2 := by
    rw [payoff_on wholeRow (Finset.mem_univ _)]
    norm_num [wholeRow,payoffUnits]
  simp only [he,Finset.sum_insert h₁,Finset.sum_insert h₂,Finset.sum_insert h₃,
    Finset.sum_singleton,mass₁,mass₂ j hsj,mass₂ k hsk,mass₃,unit_choice,pay₃]
  rw [show payoff0 tree (unitRow s).val s = 1 from singleton_payoff s,
    show payoff0 tree (paired s j).val s = 0 from binary_payoff hsj,
    show payoff0 tree (paired s k).val s = 0 from binary_payoff hsk]
  ring

variable {q : ChoiceProfile support} {v : Valuation (Fin 3)} {s j : Fin 3}

theorem loses (hg : Greedy support v q) (h : v j < v s) (u : Menu support)
    (hu : s ∈ u.val) : q.val u j = 0 :=
  le_antisymm (le_of_not_gt (fun hp => h.not_ge ((hg u j hp).2 s hu))) (q.nonneg _ _)

theorem wins (hg : Greedy support v q) (h : v j < v s) :
    q.val (paired s j) s = 1 := by
  have hn : s ≠ j := fun e => h.ne (congrArg v e.symm)
  have he := q.sum_row (paired s j)
  change (∑ i ∈ ({s,j} : Finset (Fin 3)), q.val (paired s j) i) = 1 at he
  rw [Finset.sum_insert (by simpa using hn),Finset.sum_singleton,
    loses hg h _ (by simp [paired]),add_zero] at he
  exact he

end CQL.IntermediateSingleton
