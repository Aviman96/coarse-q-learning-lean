module

public import CQL.Equilibrium.ExchangeableMenus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The three-menu illustration of Proposition D.8

Appendix lines 2403–2408, frozen PDF p. 77. Classes 0, 1 and 2 represent
A, B and C. The two binary menus have the same arbitrary positive mass.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CQL.ExchangeableThreeMenus

abbrev AB : Finset (Fin 3) := {0, 1}
abbrev AC : Finset (Fin 3) := {0, 2}
abbrev ABC : Finset (Fin 3) := Finset.univ

/-- Only the focal pairs AB and AC and the ternary menu are supported. -/
def support : MenuSupport (Fin 3) where
  menus := {AB, AC, ABC}
  support_ne := by decide
  menu_ne := by decide
  covers := by decide

private def abMenu : Menu support := ⟨AB, by decide⟩
private def acMenu : Menu support := ⟨AC, by decide⟩
private def abcMenu : Menu support := ⟨ABC, by decide⟩
private theorem all_menus : (Finset.univ : Finset (Menu support)) = {abMenu, acMenu, abcMenu} := by
  decide

/-- The extension to unsupported sizes provides a nonincreasing representative. -/
def focalPayoff (k : ℕ) : ℝ := if k ≤ 1 then 2 else 0

private theorem focalPayoff_antitone : Antitone focalPayoff := by
  intro k j hkj
  unfold focalPayoff
  split_ifs <;> norm_num
  omega

variable (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : 2 * p + q = 1)

/-- The full family with binary masses `p` and ternary mass `q`. -/
def tree : ReducedTree (Fin 3) where
  support := support
  parameters := {
    mass := fun ω => if ω.val.card = 2 then p else q
    mass_pos := fun ω => by split <;> assumption
    sum_mass := by
      rw [all_menus]
      have h₁ : abMenu ∉ ({acMenu, abcMenu} : Finset (Menu support)) := by decide
      have h₂ : acMenu ∉ ({abcMenu} : Finset (Menu support)) := by decide
      rw [Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
      have hab : abMenu.val.card = 2 := by decide
      have hac : acMenu.val.card = 2 := by decide
      have habc : abcMenu.val.card ≠ 2 := by decide
      simp only [hab, hac, habc, ↓reduceIte]
      linarith
    payoff := fun i => if i.2.val = 0 then focalPayoff (i.1.val.erase 0).card else 1
  }

local notation "T₃" => tree p q hp hq hpq

/-- The primitive probabilities in the illustration, including the zero extension. -/
theorem mass0_tree (ω : Finset (Fin 3)) :
    mass0 T₃ ω = if ω ∈ support.menus then (if ω.card = 2 then p else q) else 0 := by
  by_cases hω : ω ∈ support.menus <;> simp [mass0, tree, hω]

/-- Every available benchmark pays one. The focal payoff depends on the number of benchmarks. -/
theorem payoff0_tree (ω : Menu support) (i : Fin 3) (hi : i ∈ ω.val) :
    payoff0 T₃ ω.val i = if i = 0 then focalPayoff (ω.val.erase 0).card else 1 := by
  rw [payoff0_of_mem T₃ ω.property hi]
  rfl

theorem sizeExchangeable_tree : SizeExchangeable T₃ 0 := by
  have hsupport : ∀ B : Finset (Fin 3), 0 ∉ B → (insert 0 B ∈ support.menus ↔ 0 < B.card) := by
    decide
  intro B B' hB hB' hcard
  rw [mass0_tree, mass0_tree, Finset.card_insert_of_notMem hB, Finset.card_insert_of_notMem hB']
  simp only [hsupport B hB, hsupport B' hB', hcard]

/-- All distinct pairs in the example have nonpositive covariance, for every admissible
choice of positive masses and every finite sensitivity. -/
theorem payoffCrowdingCovariance_nonpos (β : Sensitivity) (v : Valuation (Fin 3))
    (hv : v ∈ payoffBox T₃) (i j : Fin 3) (hij : i ≠ j) :
    payoffCrowdingCovariance T₃ β v i j ≤ 0 := by
  apply payoffCrowdingCovariance_nonpos_of_sizeExchangeable T₃ 0 1 focalPayoff
    (by decide) (by decide : ∀ j : Fin 3, {j} ∉ support.menus) _ (sizeExchangeable_tree p q hp hq hpq) _ (focalPayoff_antitone.antitoneOn _)
    β v hv i j hij
  · intro ω j hj hω
    simp [payoff0_tree p q hp hq hpq ω j hω, hj]
  · intro ω hω
    simp [payoff0_tree p q hp hq hpq ω 0 hω]

/-- The payoff box of the three-menu example is `[0,2] × {1} × {1}`. -/
theorem mem_payoffBox_iff (v : Valuation (Fin 3)) :
    v ∈ payoffBox T₃ ↔ v 0 ∈ Set.Icc (0 : ℝ) 2 ∧ v 1 = 1 ∧ v 2 = 1 := by
  have hmin : payoffMin T₃ 0 = 0 := by
    apply le_antisymm
    · have h := payoffMin_le T₃ 0 (ω := abcMenu) (by decide : abcMenu ∈ menusFor support 0)
      have hc : (abcMenu.val.erase 0).card = 2 := by decide
      simpa [payoff0_tree p q hp hq hpq abcMenu 0 (by decide), hc, focalPayoff] using h
    · apply Finset.le_inf'
      intro ω hω
      rw [payoff0_tree p q hp hq hpq ω 0 (mem_menusFor.mp hω)]
      simp only [ite_true, focalPayoff]
      split <;> norm_num
  have hmax : payoffMax T₃ 0 = 2 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro ω hω
      rw [payoff0_tree p q hp hq hpq ω 0 (mem_menusFor.mp hω)]
      simp only [ite_true, focalPayoff]
      split <;> norm_num
    · have h := le_payoffMax T₃ 0 (ω := abMenu) (by decide : abMenu ∈ menusFor support 0)
      have hc : (abMenu.val.erase 0).card = 1 := by decide
      simpa [payoff0_tree p q hp hq hpq abMenu 0 (by decide), hc, focalPayoff] using h
  have hc (j : Fin 3) (hj : j ≠ 0) (ω : Menu support) (hω : j ∈ ω.val) :
      payoff0 T₃ ω.val j = 1 := by simp [payoff0_tree p q hp hq hpq ω j hω, hj]
  constructor
  · intro hv
    refine ⟨⟨hmin ▸ hv.1 0, hmax ▸ hv.2 0⟩, ?_, ?_⟩
    · exact eq_of_mem_payoffBox_of_constant T₃ (hc 1 (by decide)) hv
    · exact eq_of_mem_payoffBox_of_constant T₃ (hc 2 (by decide)) hv
  · rintro ⟨⟨hl, hu⟩, h1, h2⟩
    have hbounds (j : Fin 3) (hj : j ≠ 0) : payoffMin T₃ j ≤ 1 ∧ 1 ≤ payoffMax T₃ j := by
      obtain ⟨ω, hω⟩ := menusFor_nonempty support j
      rw [← hc j hj ω (mem_menusFor.mp hω)]
      exact ⟨payoffMin_le T₃ j hω, le_payoffMax T₃ j hω⟩
    constructor <;> intro j <;> fin_cases j
    · change payoffMin T₃ 0 ≤ v 0
      rwa [hmin]
    · change payoffMin T₃ 1 ≤ v 1
      rw [h1]
      exact (hbounds 1 (by decide)).1
    · change payoffMin T₃ 2 ≤ v 2
      rw [h2]
      exact (hbounds 2 (by decide)).1
    · change v 0 ≤ payoffMax T₃ 0
      rwa [hmax]
    · change v 1 ≤ payoffMax T₃ 1
      rw [h1]
      exact (hbounds 1 (by decide)).2
    · change v 2 ≤ payoffMax T₃ 2
      rw [h2]
      exact (hbounds 2 (by decide)).2

end CQL.ExchangeableThreeMenus
