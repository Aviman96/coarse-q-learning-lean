module

public import CQL.Welfare.StrictLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-menu family and its informed coarse oracle

Appendix F, equation (F.12) and Lemma F.7, lines 4096–4125 (PDF p. 101).
-/

@[expose] public section

noncomputable section

namespace CQL.ConflictingMenus

inductive Label | A | B | C
  deriving DecidableEq

open Label

instance : Fintype Label where
  elems := {A, B, C}
  complete s := by cases s <;> decide

structure Family where
  p : ℝ
  a : ℝ
  b : ℝ
  h : ℝ
  l : ℝ
  p_pos : 0 < p
  p_lt_one : p < 1
  l_lt_b : l < b
  b_lt_a : b < a
  a_lt_h : a < h

def ac : Finset Label := {A, C}
def bc : Finset Label := {B, C}

theorem ac_ne_bc : ac ≠ bc := by decide

def support : MenuSupport Label where
  menus := {ac, bc}
  support_ne := ⟨ac, by simp⟩
  menu_ne ω hω := by
    rcases Finset.mem_insert.mp hω with rfl | h
    · exact ⟨A, by decide⟩
    · rw [Finset.mem_singleton.mp h]
      exact ⟨B, by decide⟩
  covers s := by
    cases s with
    | A => exact ⟨ac, by simp, by decide⟩
    | B => exact ⟨bc, by simp, by decide⟩
    | C => exact ⟨ac, by simp, by decide⟩

def menuAC : Menu support := ⟨ac, by simp [support]⟩
def menuBC : Menu support := ⟨bc, by simp [support]⟩

theorem menuAC_ne_menuBC : menuAC ≠ menuBC := fun he => ac_ne_bc (congrArg Subtype.val he)

theorem menu_cases (ω : Menu support) : ω = menuAC ∨ ω = menuBC := by
  have hm : ω.val = ac ∨ ω.val = bc := by simpa [support] using ω.property
  exact hm.imp Subtype.ext Subtype.ext

theorem sum_menus (f : Menu support → ℝ) : ∑ ω, f ω = f menuAC + f menuBC := by
  have h : (Finset.univ : Finset (Menu support)) = {menuAC, menuBC} := by
    ext ω
    simp [menu_cases ω]
  rw [h]
  simp [menuAC_ne_menuBC]

theorem sum_ac (f : Label → ℝ) : ∑ s ∈ ac, f s = f A + f C := by simp [ac]
theorem sum_bc (f : Label → ℝ) : ∑ s ∈ bc, f s = f B + f C := by simp [bc]

namespace Family

variable (P : Family)

/-- Only available entries are read by the reduced tree. -/
def rowPayoff (ω : Finset Label) : Label → ℝ
  | A => P.a
  | B => P.b
  | C => if ω = ac then P.h else P.l

abbrev tree : ReducedTree Label where
  support := support
  parameters := {
    mass := fun ω => if ω = menuAC then P.p else 1 - P.p
    mass_pos := fun ω => by
      split
      · exact P.p_pos
      · exact sub_pos.mpr P.p_lt_one
    sum_mass := by
      rw [sum_menus]
      simp [menuAC_ne_menuBC.symm]
    payoff := restrictIncidences support P.rowPayoff }

@[simp] theorem mass_ac : P.tree.parameters.mass menuAC = P.p := by simp
@[simp] theorem mass_bc : P.tree.parameters.mass menuBC = 1 - P.p := by
  simp [menuAC_ne_menuBC.symm]

theorem payoff_at (ω : Menu support) {s : Label} (hs : s ∈ ω.val) :
    payoff0 P.tree ω.val s = P.rowPayoff ω.val s :=
  payoff0_of_mem P.tree ω.property hs

@[simp] theorem payoff_ac_A : payoff0 P.tree ac A = P.a :=
  (P.payoff_at menuAC (show A ∈ ac by decide)).trans rfl
@[simp] theorem payoff_ac_C : payoff0 P.tree ac C = P.h := by
  exact (P.payoff_at menuAC (show C ∈ ac by decide)).trans (by simp [rowPayoff, menuAC])
@[simp] theorem payoff_bc_B : payoff0 P.tree bc B = P.b :=
  (P.payoff_at menuBC (show B ∈ bc by decide)).trans rfl
@[simp] theorem payoff_bc_C : payoff0 P.tree bc C = P.l := by
  exact (P.payoff_at menuBC (show C ∈ bc by decide)).trans (by simp [rowPayoff, menuBC, ac_ne_bc.symm])

theorem welfare_rows (q : ChoiceProfile support) :
    welfare P.tree q =
      P.p * (q.val menuAC A * P.a + q.val menuAC C * P.h) +
      (1-P.p) * (q.val menuBC B * P.b + q.val menuBC C * P.l) := by
  unfold welfare
  rw [sum_menus]
  change P.tree.parameters.mass menuAC * (∑ s ∈ ac, _) +
    P.tree.parameters.mass menuBC * (∑ s ∈ bc, _) = _
  rw [sum_ac, sum_bc]
  simp [show menuAC.val = ac from rfl, show menuBC.val = bc from rfl, menuAC_ne_menuBC.symm]

/-- Rewards at the two endpoint policies and the two menu-wise advantages. -/
def outsideValue : ℝ := P.p * P.a + (1 - P.p) * P.b
def bothCValue : ℝ := P.p * P.h + (1 - P.p) * P.l
def highGain : ℝ := P.p * (P.h - P.a)
def lowLoss : ℝ := (1 - P.p) * (P.b - P.l)
def efficientValue : ℝ := P.p * P.h + (1 - P.p) * P.b

theorem highGain_pos : 0 < P.highGain := mul_pos P.p_pos (sub_pos.mpr P.a_lt_h)
theorem lowLoss_pos : 0 < P.lowLoss := mul_pos (sub_pos.mpr P.p_lt_one) (sub_pos.mpr P.l_lt_b)

theorem bothCValue_eq : P.bothCValue = P.outsideValue + P.highGain - P.lowLoss := by
  unfold bothCValue outsideValue highGain lowLoss
  ring

theorem efficientValue_eq : P.efficientValue = P.outsideValue + P.highGain := by
  unfold efficientValue outsideValue highGain
  ring

/-- Every feasible policy is evaluated from its two actual probabilities of choosing C. -/
theorem welfare_eq (q : ChoiceProfile support) :
    welfare P.tree q = P.outsideValue +
      P.highGain * q.val menuAC C - P.lowLoss * q.val menuBC C := by
  have hAC := q.sum_row menuAC
  have hBC := q.sum_row menuBC
  rw [show menuAC.val = ac from rfl, sum_ac] at hAC
  rw [show menuBC.val = bc from rfl, sum_bc] at hBC
  rw [P.welfare_rows, show q.val menuAC A = 1 - q.val menuAC C by linarith,
    show q.val menuBC B = 1 - q.val menuBC C by linarith]
  unfold outsideValue highGain lowLoss
  ring

theorem welfare_le_efficientValue (q : ChoiceProfile support) :
    welfare P.tree q ≤ P.efficientValue := by
  rw [P.welfare_eq, P.efficientValue_eq]
  have h := mul_le_of_le_one_right P.highGain_pos.le (q.le_one menuAC C)
  have h' := mul_nonneg P.lowLoss_pos.le (q.nonneg menuBC C)
  linarith

end Family

/-- A feasible pure policy is determined by one available class in each of the two menus. -/
def selector (i : {s : Label // s ∈ ac}) (j : {s : Label // s ∈ bc}) : Selector support :=
  fun ω => if he : ω = menuAC then ⟨i.val, he ▸ i.property⟩
    else ⟨j.val, ((menu_cases ω).resolve_left he) ▸ j.property⟩

@[simp] theorem selector_ac (i : {s : Label // s ∈ ac}) (j : {s : Label // s ∈ bc}) :
    (selector i j menuAC).val = i.val := by simp [selector]
@[simp] theorem selector_bc (i : {s : Label // s ∈ ac}) (j : {s : Label // s ∈ bc}) :
    (selector i j menuBC).val = j.val := by simp [selector, menuAC_ne_menuBC.symm]

def oracleSelector : Selector support := selector ⟨C, by decide⟩ ⟨B, by decide⟩

/-- A score representation of the strict order B ≻ C ≻ A. -/
def oracleScores : Valuation Label
  | A => 0
  | B => 2
  | C => 1

theorem oracle_strict : IsStrictSelector support oracleScores oracleSelector := by
  intro ω r hr hne
  rcases menu_cases ω with rfl | rfl <;> simp [oracleSelector] at hne ⊢ <;>
    cases r <;> simp_all [menuAC, menuBC, ac, bc, oracleScores]

namespace Family

variable (P : Family)

theorem welfare_oracleSelector : welfare P.tree (pureProfile oracleSelector) = P.efficientValue := by
  rw [P.welfare_eq, P.efficientValue_eq]
  simp [oracleSelector]

/-- F.7, coarse benchmark evaluated on the closure from (F.1). -/
theorem coarseWelfare_eq : coarseWelfare P.tree = P.efficientValue := by
  have hg := isGreatest_coarseWelfare P.tree
  apply le_antisymm
  · obtain ⟨q, _, hq⟩ := hg.1
    rw [← hq]
    exact P.welfare_le_efficientValue q
  · rw [← P.welfare_oracleSelector]
    exact hg.2 (Set.mem_image_of_mem _ oracle_strict.pureProfile_mem_commonScoreClosure)

/-- The B ≻ C ≻ A policy attains the informed coarse benchmark. -/
theorem oracle_attains : welfare P.tree (pureProfile oracleSelector) = coarseWelfare P.tree :=
  P.welfare_oracleSelector.trans P.coarseWelfare_eq.symm

end Family
end CQL.ConflictingMenus
