module

public import CQL.ScoreBoundaries.Endpoints
import Mathlib.Tactic.NormNum

/-!
# Equal constant endpoints

The example following Corollary F.7 is separate from the positive-gap example.
-/

@[expose] public section
noncomputable section

namespace CQL.ScoreBoundaries
open ConflictingMenus ConflictingMenus.Label

def heights (z : ℝ) : Valuation Label
  | A | B => 0
  | C => z

def row (m : Finset Label) := heights (if m = ac then 1 else -1)

abbrev boundary : ReducedTree Label where
  support := support
  parameters := { illustration.tree.parameters with payoff := restrictIncidences support row }

theorem equal_mass (m : Menu support) : boundary.parameters.mass m = 1/2 := by
  change illustration.tree.parameters.mass m = _
  rcases menu_cases m with rfl | rfl
  · rw [Family.mass_ac]; rfl
  · rw [Family.mass_bc]; norm_num [illustration]

theorem entry (m : Menu support) {s : Label} (hs : s ∈ m.val) :
    payoff0 boundary m.val s = row m.val s :=
  payoff0_of_mem boundary m.property hs

theorem boundary_best : UniqueBest boundary oracleSelector := by
  intro m r hr hn
  rw [entry m hr, entry m (oracleSelector m).property]
  rcases menu_cases m with rfl | rfl <;> simp [oracleSelector] at hn ⊢
  · have h : r = A := by cases r <;> simp_all [menuAC, ac]
    simp [h, menuAC, row, heights]
  · have h : r = C := by cases r <;> simp_all [menuBC, bc]
    simp [h, menuBC, row, heights, ac_ne_bc.symm]

theorem extrema :
    payoffMin boundary = heights (-1) ∧ payoffMax boundary = heights 1 := by
  have within (m : Menu support) (s : Label) (hs : s ∈ m.val) :
      heights (-1) s ≤ payoff0 boundary m.val s ∧ payoff0 boundary m.val s ≤ heights 1 s := by
    rw [entry m hs]
    rcases menu_cases m with rfl | rfl <;> cases s <;>
      norm_num [row, heights, menuAC, menuBC, ac_ne_bc.symm]
  have bounds (m : Menu support) (s : Label) (hs : s ∈ m.val) :
      payoffMin boundary s ≤ row m.val s ∧ row m.val s ≤ payoffMax boundary s := by
    rw [← entry m hs]
    exact ⟨payoffMin_le boundary s (mem_menusFor.mpr hs), le_payoffMax boundary s (mem_menusFor.mpr hs)⟩
  have ha := bounds menuAC A (by decide)
  have hb := bounds menuBC B (by decide)
  have hc := bounds menuAC C (by decide)
  have hd := bounds menuBC C (by decide)
  simp [menuAC, menuBC, row, ac_ne_bc.symm] at ha hb hc hd
  constructor
  · funext s
    apply le_antisymm
    · cases s
      · exact ha.1
      · exact hb.1
      · exact hd.1
    exact Finset.le_inf' _ _ fun m hm => (within m s (mem_menusFor.mp hm)).1
  · funext s
    apply le_antisymm (Finset.sup'_le _ _ fun m hm => (within m s (mem_menusFor.mp hm)).2)
    cases s
    · exact ha.2
    · exact hb.2
    · exact hc.2

theorem boundary_box (v : Valuation Label) :
    v ∈ payoffBox boundary ↔ v A = 0 ∧ v B = 0 ∧ v C ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [payoffBox, extrema.1, extrema.2]
  constructor
  · intro h
    exact ⟨(h.2 A).antisymm (h.1 A), (h.2 B).antisymm (h.1 B), h.1 C, h.2 C⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨fun | A => ha.ge | B => hb.ge | C => hc.1, fun | A => ha.le | B => hb.le | C => hc.2⟩

theorem no_efficient_boundary :
    ¬ ∃ v ∈ payoffBox boundary, IsStrictSelector support v oracleSelector := by
  rintro ⟨v, h, hv⟩
  obtain ⟨ha, hb, _⟩ := (boundary_box v).mp h
  obtain ⟨h₁, h₂⟩ := (efficient_iff v).mp hv
  exact ((ha.trans hb.symm).not_lt (h₂.trans h₁))

end CQL.ScoreBoundaries
