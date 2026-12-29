module

public import CQL.ThreeArguments.Range
public import CQL.ThreeArguments.Consequence
public import CQL.ThreeArguments.Planar

/-! # Three classes with unrestricted menus and payoffs -/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter ThreeClass
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v c : Valuation S} {t : ℝ}

open Degree

/-- All conclusions use the same fiber. This also applies at any specified
sensitivity for which hyperbolicity is supplied directly. -/
theorem arbitrary_tree (hs : Fintype.card S = 3) (hh : Hyperbolic T β) :
    (sveSet T β).Finite ∧
    (∀ v, IsSVE T β v →
      (normalizedStable T β v ↔ 0 < d T β v ∧ statistic T β v < 0) ∧
      (jointStable T β v ↔ 0 < d T β v ∧ statistic T β v < 0) ∧
      (bothExponential T β v ↔ 0 < d T β v ∧ statistic T β v < 0) ∧
      (d T β v < 0 → Expanding T β v 1) ∧
      (0 < d T β v → 0 < statistic T β v → Expanding T β v 2)) ∧
    (∀ [Fintype ↥(sveSet T β)], ∑ v : ↥(sveSet T β),
      (if 0 < d T β v then (1:ℤ) else -1) = 1) ∧
    (∃ v, IsSVE T β v ∧ 0 < d T β v) ∧
    ((¬∃ v, IsSVE T β v ∧ normalizedStable T β v) ↔ Test T β) ∧
    ((¬∃ v, IsSVE T β v ∧ jointStable T β v) ↔ Test T β) ∧
    (Test T β → ∃ v, IsSVE T β v ∧ 0 < d T β v ∧ 0 < statistic T β v ∧
      Expanding T β v 2 ∧ ∀ a, ∀ y ∈ relativeSpectrum T β v a, 0 < y.re) := by
  obtain ⟨hn,hj⟩ := absence T β hs hh
  exact ⟨ThreeClass.finite T β hh,classification T β hs hh,total hh,
    positive T β hh, hn,hj,fun ht => expanding_witness T β hs hh (Or.inr (hj.mpr ht))⟩

end CQL.ThreeArguments
