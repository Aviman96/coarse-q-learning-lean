module

public import CQL.Welfare.BinaryRule
import Mathlib.Tactic.NormNum

/-!
# Own-payoff-hull sharpness and the numerical illustration

Appendix Proposition F.8 (lines 4144–4163, PDF p. 102) and the static
comparison in the main example (lines 1122–1139, PDF pp. 29–30).
-/

@[expose] public section

noncomputable section

namespace CQL.ConflictingMenus

open Label Filter
open scoped Topology

def outsideSelector : Selector support := selector ⟨A, by decide⟩ ⟨B, by decide⟩
def bothCSelector : Selector support := selector ⟨C, by decide⟩ ⟨C, by decide⟩

namespace Family

variable (P : Family)

/-- Common scores with A and B at their constant own rewards and C at the given level. -/
def scores (z : ℝ) : Valuation Label
  | A => P.a
  | B => P.b
  | C => z

theorem scores_mem_payoffBox {z : ℝ} (hz : z ∈ Set.Icc P.l P.h) :
    P.scores z ∈ payoffBox P.tree := by
  have bounds (ω : Menu support) (s : Label) (hs : s ∈ ω.val) :
      payoffMin P.tree s ≤ payoff0 P.tree ω.val s ∧ payoff0 P.tree ω.val s ≤ payoffMax P.tree s :=
    ⟨payoffMin_le P.tree s (mem_menusFor.mpr hs), le_payoffMax P.tree s (mem_menusFor.mpr hs)⟩
  have hA := bounds menuAC A (by decide)
  have hB := bounds menuBC B (by decide)
  have hlo := bounds menuBC C (by decide)
  have hhi := bounds menuAC C (by decide)
  rw [show menuAC.val = ac from rfl, P.payoff_ac_A] at hA
  rw [show menuBC.val = bc from rfl, P.payoff_bc_B] at hB
  rw [show menuBC.val = bc from rfl, P.payoff_bc_C] at hlo
  rw [show menuAC.val = ac from rfl, P.payoff_ac_C] at hhi
  exact ⟨fun | A => hA.1 | B => hB.1 | C => hlo.1.trans hz.1,
    fun | A => hA.2 | B => hB.2 | C => hz.2.trans hhi.2⟩

/-- The two constant classes have degenerate payoff intervals. Only C's own-payoff interval varies. -/
theorem mem_payoffBox_iff (v : Valuation Label) :
    v ∈ payoffBox P.tree ↔ v A = P.a ∧ v B = P.b ∧ v C ∈ Set.Icc P.l P.h := by
  have hlh := (P.l_lt_b.trans (P.b_lt_a.trans P.a_lt_h)).le
  have bounds (ω : Menu support) (s : Label) (hs : s ∈ ω.val) :
      P.scores P.l s ≤ payoff0 P.tree ω.val s ∧ payoff0 P.tree ω.val s ≤ P.scores P.h s := by
    rw [P.payoff_at ω hs]
    rcases menu_cases ω with rfl | rfl <;> cases s <;>
      simp [scores, rowPayoff, menuAC, menuBC, ac_ne_bc.symm, hlh]
  have hlo : payoffMin P.tree = P.scores P.l := by
    funext s
    apply le_antisymm ((P.scores_mem_payoffBox ⟨le_rfl, hlh⟩).1 s)
    exact Finset.le_inf' _ _ fun ω hω => (bounds ω s (mem_menusFor.mp hω)).1
  have hhi : payoffMax P.tree = P.scores P.h := by
    funext s
    apply le_antisymm _ ((P.scores_mem_payoffBox ⟨hlh, le_rfl⟩).2 s)
    exact Finset.sup'_le _ _ fun ω hω => (bounds ω s (mem_menusFor.mp hω)).2
  rw [payoffBox, hlo, hhi]
  constructor
  · intro hv
    exact ⟨(hv.2 A).antisymm (hv.1 A), (hv.2 B).antisymm (hv.1 B), hv.1 C, hv.2 C⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨fun | A => ha.ge | B => hb.ge | C => hc.1, fun | A => ha.le | B => hb.le | C => hc.2⟩

theorem outside_strict : IsStrictSelector support (P.scores P.l) outsideSelector := by
  intro ω r hr hne
  rcases menu_cases ω with rfl | rfl <;> simp [outsideSelector] at hne ⊢ <;>
    cases r <;> simp_all [menuAC, menuBC, ac, bc, scores, P.l_lt_b, P.l_lt_b.trans P.b_lt_a]

theorem bothC_strict : IsStrictSelector support (P.scores P.h) bothCSelector := by
  intro ω r hr hne
  rcases menu_cases ω with rfl | rfl <;> simp [bothCSelector] at hne ⊢ <;>
    cases r <;> simp_all [menuAC, menuBC, ac, bc, scores, P.a_lt_h, P.b_lt_a.trans P.a_lt_h]

theorem welfare_outsideSelector : welfare P.tree (pureProfile outsideSelector) = P.outsideValue := by
  rw [P.welfare_eq]
  simp [outsideSelector]

theorem welfare_bothCSelector : welfare P.tree (pureProfile bothCSelector) = P.bothCValue := by
  rw [P.welfare_eq, P.bothCValue_eq]
  simp [bothCSelector]

theorem tendsto_low_welfare :
    Tendsto (fun β : Sensitivity => welfare P.tree (logitProfile support β (P.scores P.l)))
      atTop (𝓝 P.outsideValue) := by
  rw [← P.welfare_outsideSelector]
  exact ((continuous_welfare P.tree).tendsto _).comp P.outside_strict.tendsto_logitProfile

theorem tendsto_high_welfare :
    Tendsto (fun β : Sensitivity => welfare P.tree (logitProfile support β (P.scores P.h)))
      atTop (𝓝 P.bothCValue) := by
  rw [← P.welfare_bothCSelector]
  exact ((continuous_welfare P.tree).tendsto _).comp P.bothC_strict.tendsto_logitProfile

/-- F.8 sharpness. One fixed admissible score vector attains the ceiling in the high-sensitivity limit. -/
theorem sharpness :
    ∃ v ∈ payoffBox P.tree, v A = P.a ∧ v B = P.b ∧
      Tendsto (fun β : Sensitivity => welfare P.tree (logitProfile support β v)) atTop (𝓝 P.ceiling) := by
  have hlh := (P.l_lt_b.trans (P.b_lt_a.trans P.a_lt_h)).le
  rcases le_total P.bothCValue P.outsideValue with h | h
  · exact ⟨P.scores P.l, P.scores_mem_payoffBox ⟨le_rfl, hlh⟩, rfl, rfl,
      by simpa only [ceiling, max_eq_left h] using P.tendsto_low_welfare⟩
  · exact ⟨P.scores P.h, P.scores_mem_payoffBox ⟨hlh, le_rfl⟩, rfl, rfl,
      by simpa only [ceiling, max_eq_right h] using P.tendsto_high_welfare⟩

end Family

/-- The equal-mass, deterministic-payoff example in the main text. -/
def illustration : Family where
  p := 1 / 2
  a := 3 / 5
  b := 2 / 5
  h := 1
  l := 0
  p_pos := by norm_num
  p_lt_one := by norm_num
  l_lt_b := by norm_num
  b_lt_a := by norm_num
  a_lt_h := by norm_num

theorem illustration_values :
    coarseWelfare illustration.tree = 7 / 10 ∧ illustration.ceiling = 1 / 2 ∧
      coarseWelfare illustration.tree - illustration.ceiling = 1 / 5 := by
  rw [illustration.coarseWelfare_eq]
  norm_num [Family.efficientValue, Family.ceiling, Family.outsideValue, Family.bothCValue, illustration]

theorem illustration_oracle_policy :
    (oracleSelector menuAC).val = C ∧ (oracleSelector menuBC).val = B ∧
      welfare illustration.tree (pureProfile oracleSelector) = 7 / 10 := by
  exact ⟨by simp [oracleSelector], by simp [oracleSelector],
    illustration.oracle_attains.trans illustration_values.1⟩

theorem illustration_binary_bound (Q : CommonMonotoneBinaryRule) (v : Valuation Label) (hv : v B ≤ v A) :
    welfare illustration.tree (binaryProfile Q v) ≤ 1 / 2 :=
  (illustration.binary_welfare_le Q v hv).trans_eq illustration_values.2.1

theorem illustration_outside_policy :
    (outsideSelector menuAC).val = A ∧ (outsideSelector menuBC).val = B ∧
      welfare illustration.tree (pureProfile outsideSelector) = 1 / 2 := by
  refine ⟨by simp [outsideSelector], by simp [outsideSelector], illustration.welfare_outsideSelector.trans ?_⟩
  norm_num [illustration, Family.outsideValue]

end CQL.ConflictingMenus
