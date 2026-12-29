module

public import CQL.Equilibrium.HighShiftMixing
import Mathlib.Tactic.Linarith

/-!
# Group masses for December Proposition D.5

The three sums are over singleton menus, all menus contained in a group,
and choices of a member of the group, respectively. All arguments below
allow arbitrary positive menu probabilities on the fixed support.
-/

@[expose] public section
noncomputable section

open Finset
namespace CQL.HighSingleton

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def groupSingleton (A : Finset S) : ℝ := ∑ s ∈ A, mass0 T {s}

def containedMass (A : Finset S) : ℝ :=
  ∑ ω : Menu T.support, if ω.val ⊆ A then T.parameters.mass ω else 0

def groupSelection (q : ChoiceProfile T.support) (A : Finset S) : ℝ :=
  ∑ s ∈ A, selectionMass T q s

def groupRatio (A : Finset S) : ℝ := groupSingleton T A / containedMass T A

def StrictGroups : Prop :=
  ∀ A : Finset S, A.Nonempty → A ≠ univ →
    singletonProbability T * containedMass T A < groupSingleton T A

theorem containedMass_pos (h : Assumptions T) {A : Finset S} (ha : A.Nonempty) :
    0 < containedMass T A := by
  obtain ⟨i, hi⟩ := ha
  have sub : (singletonRow T h i).val ⊆ A := singleton_subset_iff.mpr hi
  apply sum_pos'
  · intro ω _
    split
    · exact (T.parameters.mass_pos ω).le
    · exact le_rfl
  · exact ⟨singletonRow T h i, mem_univ _, by rw [ite_eq_left sub]; exact T.parameters.mass_pos _⟩

theorem groupSingleton_pos (h : Assumptions T) {A : Finset S} (ha : A.Nonempty) :
    0 < groupSingleton T A :=
  sum_pos (fun i _ => (mass0_pos_iff T _).mpr (h.singleton i)) ha

theorem contained_singleton (h : Assumptions T) (s : S) :
    containedMass T {s} = mass0 T {s} := by
  rw [containedMass, sum_eq_single_of_mem (singletonRow T h s) (mem_univ _)]
  · rw [ite_eq_left (show (singletonRow T h s).val ⊆ {s} from Subset.rfl)]
    exact (mass0_of_mem T (h.singleton s)).symm
  intro ω _ hne
  apply ite_eq_right
  intro hsub
  apply hne
  apply Subtype.ext
  exact eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨T.support.menu_ne _ ω.property, fun x hx => mem_singleton.mp (hsub hx)⟩

theorem contained_univ : containedMass T univ = 1 := by
  simp only [containedMass, ite_eq_left (subset_univ _)]
  exact T.parameters.sum_mass

theorem groupRatio_univ : groupRatio T univ = singletonProbability T := by
  rw [groupRatio, contained_univ, div_one]
  rfl

theorem groupRatio_singleton (h : Assumptions T) (s : S) : groupRatio T {s} = 1 := by
  rw [groupRatio, groupSingleton, sum_singleton, contained_singleton T h]
  exact div_self ((mass0_pos_iff T _).mpr (h.singleton s)).ne'

theorem groupSelection_rows (q : ChoiceProfile T.support) (A : Finset S) :
    groupSelection T q A = ∑ ω : Menu T.support, T.parameters.mass ω * ∑ s ∈ A, q.val ω s := by
  simp only [groupSelection, selectionMass_eq_sum_univ, mul_sum]
  exact sum_comm

private theorem row_total (q : ChoiceProfile T.support) (ω : Menu T.support) {A : Finset S}
    (hω : ω.val ⊆ A) : ∑ s ∈ A, q.val ω s = 1 := by
  rw [← q.sum_row ω]
  exact (sum_subset hω fun i _ hi => q.of_notMem ω hi).symm

private theorem row_le (q : ChoiceProfile T.support) (ω : Menu T.support) (A : Finset S) :
    (if ω.val ⊆ A then T.parameters.mass ω else 0) ≤ T.parameters.mass ω * ∑ s ∈ A, q.val ω s := by
  split
  next hω => rw [row_total T q ω hω, mul_one]
  next => exact mul_nonneg (T.parameters.mass_pos ω).le (sum_nonneg fun s _ => q.nonneg ω s)

theorem containedMass_le_selection (q : ChoiceProfile T.support) (A : Finset S) :
    containedMass T A ≤ groupSelection T q A := by
  rw [groupSelection_rows]
  exact sum_le_sum fun ω _ => row_le T q ω A

/-- All selection of group members comes from contained menus. -/
theorem containedMass_eq_selection (q : ChoiceProfile T.support) {A : Finset S}
    (h : ∀ ω : Menu T.support, ∀ i ∈ A, 0 < q.val ω i → ω.val ⊆ A) :
    containedMass T A = groupSelection T q A := by
  rw [groupSelection_rows]
  refine sum_congr rfl fun ω _ => ?_
  split
  next hω => rw [row_total T q ω hω, mul_one]
  next hω =>
    rw [sum_eq_zero (fun i hi => le_antisymm (le_of_not_gt (fun hp => hω (h ω i hi hp)))
      (q.nonneg ω i)), mul_zero]

/-- Every nontrivial cut is crossed by a supported menu. -/
theorem crossing (h : Connected T) {A : Finset S} (ha : A.Nonempty) (hne : A ≠ univ) :
    ∃ (ω : Menu T.support) (i : S), i ∈ A ∧ i ∈ ω.val ∧ ¬ ω.val ⊆ A := by
  by_contra! hno
  obtain ⟨i, hi⟩ := ha
  apply hne
  apply eq_univ_of_forall
  intro j
  induction h i j with
  | refl => exact hi
  | @tail a b _ hab ih =>
    obtain ⟨ω, hω⟩ := hab.2
    obtain ⟨ha', hb'⟩ := (mem_pairMenus T a b).mp hω
    exact hno ω a ih ha' hb'

theorem containedMass_lt_selection (h : Connected T) (q : ChoiceProfile T.support)
    (full : ∀ ω i, i ∈ ω.val → 0 < q.val ω i) {A : Finset S} (ha : A.Nonempty)
    (hne : A ≠ univ) : containedMass T A < groupSelection T q A := by
  rw [groupSelection_rows]
  obtain ⟨ω, i, hi, him, hout⟩ := crossing T h ha hne
  refine sum_lt_sum (fun ν _ => row_le T q ν A) ⟨ω, mem_univ _, ?_⟩
  rw [ite_eq_right hout]
  exact mul_pos (T.parameters.mass_pos ω)
    (sum_pos' (fun s _ => q.nonneg ω s) ⟨i, hi, full ω i him⟩)

end CQL.HighSingleton
