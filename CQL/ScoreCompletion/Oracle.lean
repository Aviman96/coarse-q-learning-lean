module

public import CQL.ScoreBoundaries.Schedule
public import CQL.Welfare.MixedIllustration
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The oracle for the two competitive menus

December 24, lines 1253–1259 and 6595–6604. The comparison between the
two endpoint payoffs is irrelevant for the opening benchmark. Each endpoint
faces C in its own row. The same calculation also covers the example after F.7.
-/

@[expose] public section
noncomputable section

namespace CQL.ScoreCompletion
open ConflictingMenus ConflictingMenus.Label ScoreBoundaries

def familyRow (b : ℝ) (m : Finset Label) : Valuation Label
  | A => 3/5
  | B => b
  | C => if m = ac then 1 else 0

/-- Only the payoff of B varies. No order on the two endpoint payoffs is built in. -/
abbrev table (b : ℝ) : ReducedTree Label where
  support := support
  parameters := { illustration.tree.parameters with payoff := restrictIncidences support (familyRow b) }

theorem table_cases : table (2/3) = Mixed.tree ∧ table (2/5) = illustration.tree := by
  have hm : familyRow (2/3) = Mixed.row := by
    funext w i
    cases i <;> rfl
  have hl : familyRow (2/5) = illustration.rowPayoff := by
    funext w i
    cases i <;> rfl
  constructor
  · unfold table
    rw [hm]
  · unfold table
    rw [hl]

theorem table_payoffs (b : ℝ) :
    payoff0 (table b) ac A = 3/5 ∧ payoff0 (table b) ac C = 1 ∧
    payoff0 (table b) bc B = b ∧ payoff0 (table b) bc C = 0 := by
  have cell (w : Menu support) (s : Label) (hs : s ∈ w.val) :
      payoff0 (table b) w.val s = familyRow b w.val s :=
    payoff0_of_mem (table b) w.property hs
  exact ⟨cell menuAC A (by decide), (cell menuAC C (by decide)).trans (ite_eq_left rfl),
    cell menuBC B (by decide), (cell menuBC C (by decide)).trans (ite_eq_right ac_ne_bc.symm)⟩

/-- The order on all three classes, the selected labels, and the two optima. -/
structure Oracle (p : Parameters support) (value : ℝ) : Prop where
  mass : ∀ w, p.mass w = 1/2
  ranking : oracleScores A < oracleScores C ∧ oracleScores C < oracleScores B
  strict : IsStrictSelector support oracleScores oracleSelector
  choices : (oracleSelector menuAC).val = C ∧ (oracleSelector menuBC).val = B
  best : UniqueBest ⟨support,p⟩ oracleSelector
  attained : welfare ⟨support,p⟩ (pureProfile oracleSelector) = value
  coarse : coarseWelfare ⟨support,p⟩ = value
  menu : menuWelfare ⟨support,p⟩ = value

theorem oracle_of_rows {p : Parameters support} {v : ℝ}
    (hm : ∀ w, p.mass w = 1/2) (hb : UniqueBest ⟨support,p⟩ oracleSelector)
    (hv : (payoff0 ⟨support,p⟩ ac C + payoff0 ⟨support,p⟩ bc B)/2 = v) :
    Oracle p v := by
  have ha := illustration_oracle_policy.1
  have hc := illustration_oracle_policy.2.1
  have h : welfare ⟨support,p⟩ (pureProfile oracleSelector) = v := by
    rw [welfare_pureProfile, sum_menus]
    simp only [hm, ha, hc, show menuAC.val = ac from rfl, show menuBC.val = bc from rfl]
    rw [← hv]
    ring
  have he : menuWelfare ⟨support,p⟩ = v := by
    rw [← h]
    simp only [welfare_pureProfile, menuWelfare, hb.menuMax_eq]
  exact ⟨hm, by norm_num [oracleScores], oracle_strict, ⟨ha,hc⟩, hb, h,
    (coarseWelfare_eq_menuWelfare_of_strictScore hb oracle_strict).trans he, he⟩

/-- Main text, before specializing to either learning experiment. -/
theorem family_oracle (b : ℝ) (hb : 0 < b) : Oracle (table b).parameters ((1+b)/2) := by
  obtain ⟨ha,hc,hd,he⟩ := table_payoffs b
  refine oracle_of_rows equal_mass ?_ ?_
  · intro w s hs hn
    rcases menu_cases w with rfl | rfl <;> simp [oracleSelector] at hn ⊢
    · have h : s = A := by cases s <;> simp_all [menuAC, ac]
      rw [h, show menuAC.val = ac from rfl, ha, hc]
      norm_num
    · have h : s = C := by cases s <;> simp_all [menuBC, bc]
      rw [h, show menuBC.val = bc from rfl, he, hd]
      exact hb
  · rw [hc, hd]

theorem boundary_payoffs :
    payoff0 boundary ac A = 0 ∧ payoff0 boundary ac C = 1 ∧
    payoff0 boundary bc B = 0 ∧ payoff0 boundary bc C = -1 := by
  refine ⟨entry menuAC (by decide), ?_, entry menuBC (by decide), ?_⟩
  · exact (entry menuAC (s := C) (by decide)).trans (by simp [row, heights, menuAC])
  · exact (entry menuBC (s := C) (by decide)).trans
      (by simp [row, heights, menuBC, ac_ne_bc.symm])

theorem boundary_oracle : Oracle boundary.parameters (1/2) := by
  refine oracle_of_rows equal_mass boundary_best ?_
  rw [boundary_payoffs.2.1, boundary_payoffs.2.2.1, add_zero]

end CQL.ScoreCompletion
