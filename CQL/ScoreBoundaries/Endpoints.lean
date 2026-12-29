module

public import CQL.Welfare.Sharpness
public import CQL.Welfare.FeasibleScores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A nonadjacent obstruction to efficient own-payoff scores

December 24, Appendix F.4. The two comparisons are feasible separately.
-/

@[expose] public section
noncomputable section

namespace CQL.ScoreBoundaries
open ConflictingMenus ConflictingMenus.Label

theorem edges (s t : Label) :
    EfficientEdge oracleSelector s t ↔ (s = B ∧ t = C) ∨ (s = C ∧ t = A) := by
  constructor
  · rintro ⟨m, rfl, h, hne⟩
    rcases menu_cases m with rfl | rfl <;> simp [oracleSelector] at hne ⊢ <;>
      cases t <;> simp_all [menuAC, menuBC, ac, bc]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨menuBC, by simp [oracleSelector], by decide, by decide⟩
    · exact ⟨menuAC, by simp [oracleSelector], by decide, by decide⟩

theorem efficient_iff (v : Valuation Label) :
    IsStrictSelector support v oracleSelector ↔ v C < v B ∧ v A < v C := by
  rw [isStrictSelector_iff_edge]
  constructor
  · intro h
    exact ⟨h B C ((edges B C).2 (.inl ⟨rfl, rfl⟩)), h C A ((edges C A).2 (.inr ⟨rfl, rfl⟩))⟩
  · rintro ⟨hb, ha⟩ i j e
    rcases (edges i j).mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb
    · exact ha

theorem low_best : UniqueBest illustration.tree oracleSelector := by
  intro m r hr hn
  rcases menu_cases m with rfl | rfl <;> simp [oracleSelector] at hn ⊢
  · have h : r = A := by cases r <;> simp_all [menuAC, ac]
    rw [h, show menuAC.val = ac from rfl, Family.payoff_ac_A, Family.payoff_ac_C]
    norm_num [illustration]
  · have h : r = C := by cases r <;> simp_all [menuBC, bc]
    rw [h, show menuBC.val = bc from rfl, Family.payoff_bc_C, Family.payoff_bc_B]
    norm_num [illustration]

theorem low_box (v : Valuation Label) :
    v ∈ payoffBox illustration.tree ↔ v A = 3/5 ∧ v B = 2/5 ∧ v C ∈ Set.Icc (0 : ℝ) 1 :=
  illustration.mem_payoffBox_iff v

theorem separate_comparisons (s t : Label) (e : EfficientEdge oracleSelector s t) :
    ∃ v ∈ payoffBox illustration.tree, v t < v s := by
  rcases (edges s t).mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨illustration.scores 0, illustration.scores_mem_payoffBox ?_, ?_⟩ <;>
      norm_num [Family.scores, illustration]
  · refine ⟨illustration.scores 1, illustration.scores_mem_payoffBox ?_, ?_⟩ <;>
      norm_num [Family.scores, illustration]

theorem no_joint_comparison :
    ¬ ∃ v ∈ payoffBox illustration.tree, IsStrictSelector support v oracleSelector := by
  rintro ⟨v, h, hv⟩
  obtain ⟨ha, hb, _⟩ := (low_box v).mp h
  obtain ⟨h₁, h₂⟩ := (efficient_iff v).mp hv
  linarith

end CQL.ScoreBoundaries
