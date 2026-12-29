module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma

/-!
# Supported class menus

Appendix A, lines 37–44 and 125–159 (PDF pp. 46, 48), and Appendix B,
lines 700–716 (p. 55). At fixed support, only menu probabilities and
payoffs at available menu/class pairs are parameters.
-/

@[expose] public section

namespace CQL

open scoped NNReal

structure MenuSupport (S : Type*) [Fintype S] [DecidableEq S] where
  menus : Finset (Finset S)
  support_ne : menus.Nonempty
  menu_ne : ∀ ω ∈ menus, ω.Nonempty
  covers : ∀ s : S, ∃ ω ∈ menus, s ∈ ω

abbrev Valuation (S : Type*) := S → ℝ
abbrev Sensitivity := ℝ≥0

/-- Probability vectors in the relative interior of the finite simplex. -/
def positiveSimplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {p | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}

abbrev PositiveSimplex (I : Type*) [Fintype I] := ↥(positiveSimplex I)

variable {S : Type*} [Fintype S] [DecidableEq S]

abbrev Menu (H : MenuSupport S) := {ω : Finset S // ω ∈ H.menus}
abbrev Incidence (H : MenuSupport S) := (ω : Menu H) × {s : S // s ∈ ω.val}

theorem MenuSupport.nonempty_menu (H : MenuSupport S) : Nonempty (Menu H) := by
  obtain ⟨ω, hω⟩ := H.support_ne
  exact ⟨⟨ω, hω⟩⟩

theorem MenuSupport.nonempty_class (H : MenuSupport S) : Nonempty S := by
  obtain ⟨ω, hω⟩ := H.support_ne
  obtain ⟨s, _⟩ := H.menu_ne ω hω
  exact ⟨s⟩

structure Parameters (H : MenuSupport S) where
  mass : Menu H → ℝ
  mass_pos : ∀ ω, 0 < mass ω
  sum_mass : ∑ ω, mass ω = 1
  payoff : Incidence H → ℝ

/-- Appendix B, lines 822–829. The payoff coordinates range independently over all incidences. -/
def parametersEquivProd (H : MenuSupport S) :
    Parameters H ≃ PositiveSimplex (Menu H) × (Incidence H → ℝ) where
  toFun p := (⟨p.mass, p.mass_pos, p.sum_mass⟩, p.payoff)
  invFun x := ⟨x.1.val, x.1.property.1, x.1.property.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

structure ReducedTree (S : Type*) [Fintype S] [DecidableEq S] where
  support : MenuSupport S
  parameters : Parameters support

/-- Supported menus containing a given class. -/
def menusFor (H : MenuSupport S) (s : S) : Finset (Menu H) :=
  Finset.univ.filter fun ω => s ∈ ω.val

@[simp] theorem mem_menusFor {H : MenuSupport S} {ω : Menu H} {s : S} :
    ω ∈ menusFor H s ↔ s ∈ ω.val := by simp [menusFor]

theorem menusFor_nonempty (H : MenuSupport S) (s : S) : (menusFor H s).Nonempty := by
  obtain ⟨ω, hω, hs⟩ := H.covers s
  exact ⟨⟨ω, hω⟩, mem_menusFor.mpr hs⟩

/-- Probability of a class menu, including menus outside the support. -/
def mass0 (T : ReducedTree S) (ω : Finset S) : ℝ :=
  if hω : ω ∈ T.support.menus then T.parameters.mass ⟨ω, hω⟩ else 0

@[simp] theorem mass0_of_mem (T : ReducedTree S) {ω : Finset S} (hω : ω ∈ T.support.menus) :
    mass0 T ω = T.parameters.mass ⟨ω, hω⟩ := by simp [mass0, hω]

@[simp] theorem mass0_of_notMem (T : ReducedTree S) {ω : Finset S} (hω : ω ∉ T.support.menus) :
    mass0 T ω = 0 := by simp [mass0, hω]

@[simp] theorem mass0_pos_iff (T : ReducedTree S) (ω : Finset S) :
    0 < mass0 T ω ↔ ω ∈ T.support.menus := by
  by_cases hω : ω ∈ T.support.menus <;> simp [hω, T.parameters.mass_pos]

theorem sum_mass0 (T : ReducedTree S) : ∑ ω, mass0 T ω = 1 := by
  calc
    ∑ ω, mass0 T ω = ∑ ω ∈ T.support.menus.attach, T.parameters.mass ω :=
      (Finset.sum_attach_eq_sum_dite _ _).symm
    _ = 1 := T.parameters.sum_mass

/-- Extend any array of real incidence values by zero. -/
def extendIncidences (H : MenuSupport S) (f : Incidence H → ℝ) (ω : Finset S) (s : S) : ℝ :=
  if hω : ω ∈ H.menus then
    if hs : s ∈ ω then f ⟨⟨ω, hω⟩, ⟨s, hs⟩⟩ else 0
  else 0

/-- Read a total menu/class array only at supported incidences. -/
def restrictIncidences (H : MenuSupport S) (f : Finset S → S → ℝ) (i : Incidence H) : ℝ :=
  f i.1.val i.2.val

@[simp] theorem extendIncidences_apply (H : MenuSupport S) (f : Incidence H → ℝ)
    {ω : Finset S} {s : S} (hω : ω ∈ H.menus) (hs : s ∈ ω) :
    extendIncidences H f ω s = f ⟨⟨ω, hω⟩, ⟨s, hs⟩⟩ := by simp [extendIncidences, hω, hs]

@[simp] theorem restrict_extendIncidences (H : MenuSupport S) (f : Incidence H → ℝ) :
    restrictIncidences H (extendIncidences H f) = f := by
  funext i
  exact extendIncidences_apply H f i.1.property i.2.property

theorem extend_restrictIncidences_on (H : MenuSupport S) (f : Finset S → S → ℝ)
    {ω : Finset S} {s : S} (hω : ω ∈ H.menus) (hs : s ∈ ω) :
    extendIncidences H (restrictIncidences H f) ω s = f ω s :=
  extendIncidences_apply H _ hω hs

/-- Zero extension of the tree's incidence payoffs to all menu/class pairs. -/
def payoff0 (T : ReducedTree S) : Finset S → S → ℝ :=
  extendIncidences T.support T.parameters.payoff

@[simp] theorem payoff0_of_mem (T : ReducedTree S) {ω : Finset S} {s : S}
    (hω : ω ∈ T.support.menus) (hs : s ∈ ω) :
    payoff0 T ω s = T.parameters.payoff ⟨⟨ω, hω⟩, ⟨s, hs⟩⟩ :=
  extendIncidences_apply _ _ hω hs

@[simp] theorem payoff0_of_unsupported (T : ReducedTree S) {ω : Finset S}
    (hω : ω ∉ T.support.menus) (s : S) : payoff0 T ω s = 0 := by
  simp [payoff0, extendIncidences, hω]

@[simp] theorem payoff0_of_notMem (T : ReducedTree S) (ω : Finset S) {s : S}
    (hs : s ∉ ω) : payoff0 T ω s = 0 := by
  by_cases hω : ω ∈ T.support.menus <;> simp [payoff0, extendIncidences, hω, hs]

noncomputable section

/-- Ex ante probability that class `s` is available. -/
def availability (T : ReducedTree S) (s : S) : ℝ :=
  ∑ ω ∈ menusFor T.support s, T.parameters.mass ω

theorem availability_pos (T : ReducedTree S) (s : S) : 0 < availability T s :=
  Finset.sum_pos (fun ω _ => T.parameters.mass_pos ω) (menusFor_nonempty T.support s)

theorem availability_le_one (T : ReducedTree S) (s : S) : availability T s ≤ 1 :=
  (Finset.sum_le_univ_sum_of_nonneg fun ω => (T.parameters.mass_pos ω).le).trans_eq
    T.parameters.sum_mass

end
end CQL
