module

public import CQL.Core.Equilibrium
public import Mathlib.Analysis.Normed.Module.Basic

/-! Appendix B, Lemma B.5 and Corollary B.7, pp. 60–62. Strictness of a menu
concerns its winning class. Several closest menus may have the same winner. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S] {T : ReducedTree S}
  {u : Valuation S} {a : Selector T.support}

/-- B.5.p1. Injectivity is used only on the distinct globally winning labels. -/
theorem IsStrictVE.exists_uniqueClosestWinner (h : IsStrictVE T u) :
    ∃ a : Selector T.support, IsStrictSelector T.support u a ∧ HasUniqueClosestWinner T.support u a := by
  obtain ⟨a, ha, _, hinj⟩ := h
  refine ⟨a, ha, fun s => ?_⟩
  obtain ⟨ω, hω⟩ := menusFor_nonempty T.support s
  have hn : (winningClassesFor a s).Nonempty :=
    ⟨(a ω).val, mem_winningClassesFor.mpr ⟨ω, mem_menusFor.mp hω, rfl⟩⟩
  obtain ⟨t, ht, hmin⟩ := (winningClassesFor a s).exists_min_image u hn
  have hw {r : S} (hr : r ∈ winningClassesFor a s) : r ∈ WinningClasses a := by
    obtain ⟨ν, _, hν⟩ := mem_winningClassesFor.mp hr
    exact ⟨ν, hν⟩
  exact ⟨t, ⟨ht, hmin⟩, fun r hr => hinj (hw hr.1) (hw ht) (le_antisymm (hr.2 t ht) (hmin r hr.1))⟩

/-- Each retained class wins somewhere under coverage. Its own valuation is
strictly below any other winner that meets it, even if unrelated winners tie. -/
theorem IsStrictSelector.hasUniqueClosestWinner_of_covers (ha : IsStrictSelector T.support u a)
    (hc : CoversClasses a) : HasUniqueClosestWinner T.support u a := by
  intro s
  obtain ⟨ω, hw⟩ := hc s
  have hs : s ∈ winningClassesFor a s := mem_winningClassesFor.mpr
    ⟨ω, hw ▸ (a ω).property, hw⟩
  have hlt {r : S} (hr : r ∈ winningClassesFor a s) (hne : r ≠ s) : u s < u r := by
    obtain ⟨ν, hv, rfl⟩ := mem_winningClassesFor.mp hr
    exact ha ν s hv hne.symm
  refine ⟨s, ⟨hs, fun r hr => ?_⟩, fun r hr => ?_⟩
  · by_cases he : r = s
    · exact he ▸ le_rfl
    · exact (hlt hr he).le
  · by_contra hne
    exact (hlt hr.1 hne).not_ge (hr.2 s hs)

/-- Identify all minimizing rows and all strictly separated competing winners,
using one minimizing class for each focal class. -/
theorem IsStrictSelector.exists_closestWinner (ha : IsStrictSelector T.support u a)
    (hu : HasUniqueClosestWinner T.support u a) :
    ∃ t : S → S, ∀ s, t s ∈ winningClassesFor a s ∧
      (∀ ω ∈ menusFor T.support s, ω ∈ closestMenus T u s ↔ (a ω).val = t s) ∧
      ∀ ω ∈ menusFor T.support s, (a ω).val ≠ t s → u (t s) < u (a ω).val := by
  let t (s : S) := (hu s).exists.choose
  have ht (s : S) := (hu s).exists.choose_spec
  refine ⟨t, fun s => ⟨(ht s).1, ?_, ?_⟩⟩
  · intro ω hω
    rw [ha.mem_closestMenus_iff]
    constructor
    · rintro ⟨_, hmin⟩
      apply (hu s).unique _ (ht s)
      exact ⟨mem_winningClassesFor.mpr ⟨ω, mem_menusFor.mp hω, rfl⟩, fun r hr => by
        obtain ⟨ν, hv, rfl⟩ := mem_winningClassesFor.mp hr
        exact hmin ν hv⟩
    · intro hw
      exact ⟨mem_menusFor.mp hω, fun ν hν => hw ▸ (ht s).2 _ (mem_winningClassesFor.mpr ⟨ν, hν, rfl⟩)⟩
  · intro ω hw hne
    have hm : (a ω).val ∈ winningClassesFor a s := mem_winningClassesFor.mpr ⟨ω, mem_menusFor.mp hw, rfl⟩
    apply lt_of_le_of_ne ((ht s).2 _ hm)
    intro eq
    exact hne ((hu s).unique ⟨hm, fun r hr => eq ▸ (ht s).2 r hr⟩ (ht s))

/-- A single positive margin persists throughout a closed ambient sup ball for
every coordinate comparison strict at the center. Tied coordinates impose no inequality. -/
theorem exists_closedBall_strict_gaps (T : ReducedTree S) (u : Valuation S) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ ∀ v ∈ Metric.closedBall u r,
      ∀ s t, u s < u t → η ≤ v t - v s := by
  let := T.support.nonempty_class
  let gap (p : S × S) : ℝ := if u p.1 < u p.2 then u p.2 - u p.1 else 1
  let m := Finset.univ.inf' Finset.univ_nonempty gap
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun p _ => by
    unfold gap
    split
    · exact sub_pos.mpr (by assumption)
    · exact zero_lt_one
  refine ⟨m/4, m/2, by linarith, by linarith, fun v hv s t hst => ?_⟩
  have hu : ‖v-u‖ ≤ m/4 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
  have h (j : S) : |v j - u j| ≤ m/4 := (norm_le_pi_norm (v-u) j).trans hu
  have hst' : m ≤ u t - u s := by
    simpa [gap, hst] using (Finset.inf'_le gap (Finset.mem_univ (s,t)))
  linarith [(abs_le.mp (h s)).2, (abs_le.mp (h t)).1]

end CQL
