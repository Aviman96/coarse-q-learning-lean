module

public import CQL.Core.ReducedTree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

/-!
# Closest-loss menus

Appendix B, lines 1014–1031 (Lemma B.4, PDF p. 60) and 1057–1066
(equation B.8, p. 60), and main text, lines 563–605 (pp. 15–16).
The loss of choosing a class is defined on a supported incidence. Every
minimizing menu enters the closest-loss payoff average with its tree mass.
-/

@[expose] public section

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable section

/-- The maximum class valuation on a supported, nonempty menu. -/
def menuMax (H : MenuSupport S) (v : Valuation S) (ω : Menu H) : ℝ :=
  ω.val.sup' (H.menu_ne ω.val ω.property) v

theorem le_menuMax (H : MenuSupport S) (v : Valuation S) (ω : Menu H) {s : S}
    (hs : s ∈ ω.val) : v s ≤ menuMax H v ω :=
  Finset.le_sup' v hs

theorem menuMax_le_iff (H : MenuSupport S) (v : Valuation S) (ω : Menu H) (z : ℝ) :
    menuMax H v ω ≤ z ↔ ∀ r ∈ ω.val, v r ≤ z :=
  Finset.sup'_le_iff _ _

/-- Valuation lost by choosing the indicated available class. -/
def loss (H : MenuSupport S) (v : Valuation S) (i : Incidence H) : ℝ :=
  menuMax H v i.1 - v i.2.val

theorem loss_nonneg (H : MenuSupport S) (v : Valuation S) (i : Incidence H) :
    0 ≤ loss H v i :=
  sub_nonneg.mpr (le_menuMax H v i.1 i.2.property)

/-- All menus with minimum loss among the supported menus containing `s`. -/
def closestMenus (T : ReducedTree S) (v : Valuation S) (s : S) : Finset (Menu T.support) :=
  (menusFor T.support s).filter fun ω =>
    ∀ ν ∈ menusFor T.support s, menuMax T.support v ω - v s ≤ menuMax T.support v ν - v s

theorem mem_closestMenus {T : ReducedTree S} {v : Valuation S} {s : S} {ω : Menu T.support} :
    ω ∈ closestMenus T v s ↔
      ∃ hs : s ∈ ω.val, ∀ (ν : Menu T.support) (ht : s ∈ ν.val),
        loss T.support v ⟨ω, ⟨s, hs⟩⟩ ≤ loss T.support v ⟨ν, ⟨s, ht⟩⟩ := by
  simp [closestMenus, loss]

theorem closestMenus_nonempty (T : ReducedTree S) (v : Valuation S) (s : S) :
    (closestMenus T v s).Nonempty := by
  obtain ⟨ω, hω, hmin⟩ := (menusFor T.support s).exists_min_image
    (fun ν => menuMax T.support v ν - v s) (menusFor_nonempty T.support s)
  exact ⟨ω, Finset.mem_filter.mpr ⟨hω, hmin⟩⟩

/-- Tree probability of the entire closest-menu set for `s`. -/
def closestMass (T : ReducedTree S) (v : Valuation S) (s : S) : ℝ :=
  ∑ ω ∈ closestMenus T v s, T.parameters.mass ω

theorem closestMass_pos (T : ReducedTree S) (v : Valuation S) (s : S) :
    0 < closestMass T v s :=
  Finset.sum_pos (fun ω _ => T.parameters.mass_pos ω) (closestMenus_nonempty T v s)

/-- The payoff average weighted by tree probabilities across all closest menus. -/
def closestAssessment (T : ReducedTree S) (v : Valuation S) : Valuation S := fun s =>
  (∑ ω ∈ closestMenus T v s, T.parameters.mass ω * payoff0 T ω.val s) / closestMass T v s

/-- The equalities in main equation (7) and Appendix equation (B.8). -/
def IsClosestConsistent (T : ReducedTree S) (v : Valuation S) : Prop :=
  ∀ s, v s = closestAssessment T v s

end
end CQL
