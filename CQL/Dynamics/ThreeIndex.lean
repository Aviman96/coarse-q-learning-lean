module

public import CQL.Dynamics.ThreeStability
public import CQL.Equilibrium.EquilibriumIndex

/-!
# The equilibrium index and the global three-class test

December E.4 and Main Lemma 3.1. The sum is over distinct equilibria,
and the two expanding directions in the witness belong to the quotient
by common shifts. The stochastic assertion in the subsequent discussion
would also need general avoidance of unstable equilibria.
-/

@[expose] public section
noncomputable section
namespace CQL.ThreeClass
open CQL.Regularity

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

theorem finite (hh : Hyperbolic T β) : (sveSet T β).Finite :=
  finite_of_regular T (regular_of_hyperbolic T β hh)

theorem degree [Fintype ↥(sveSet T β)] (hh : Hyperbolic T β) :
    (∑ v : ↥(sveSet T β), if 0 < d T β v then (1 : ℝ) else -1) = 1 :=
  signed_sum T β (regular_of_hyperbolic T β hh)

theorem positive (hh : Hyperbolic T β) : ∃ v, IsSVE T β v ∧ 0 < d T β v :=
  positive_witness T β (regular_of_hyperbolic T β hh)

theorem main_lemma (hs : Fintype.card S = 3) (hh : Hyperbolic T β) :
    (∃ v, IsSVE T β v ∧ 0 < d T β v) ∧
    ((¬∃ v, IsSVE T β v ∧ jointStable T β v) ↔
      ∀ v, IsSVE T β v → 0 < d T β v → 0 < statistic T β v) :=
  ⟨positive T β hh, (absence T β hs hh).2⟩

theorem expanding_witness (hs : Fintype.card S = 3) (hh : Hyperbolic T β)
    (hn : (¬∃ v, IsSVE T β v ∧ normalizedStable T β v) ∨
      (¬∃ v, IsSVE T β v ∧ jointStable T β v)) :
    ∃ v, IsSVE T β v ∧ 0 < d T β v ∧ 0 < statistic T β v ∧
      Expanding T β v 2 ∧ ∀ a, ∀ y ∈ relativeSpectrum T β v a, 0 < y.re := by
  obtain ⟨v, hv, hd⟩ := positive T β hh
  have he := absence T β hs hh
  have ht := hn.elim he.1.mp he.2.mp
  exact ⟨v, hv, hd, positive_unstable T β v hs (hh v hv) hd (ht v hv hd).le⟩

theorem classification (hs : Fintype.card S = 3) (hh : Hyperbolic T β) :
    ∀ v, IsSVE T β v →
      (normalizedStable T β v ↔ 0 < d T β v ∧ statistic T β v < 0) ∧
      (jointStable T β v ↔ 0 < d T β v ∧ statistic T β v < 0) ∧
      (bothExponential T β v ↔ 0 < d T β v ∧ statistic T β v < 0) ∧
      (d T β v < 0 → Expanding T β v 1) ∧
      (0 < d T β v → 0 < statistic T β v → Expanding T β v 2) := by
  intro v hv
  obtain ⟨hn, hj, he⟩ := stability T β v hs hv (hh v hv)
  exact ⟨hn, hj, he, one_unstable T β v hs (hh v hv),
    fun hd ht => (positive_unstable T β v hs (hh v hv) hd ht.le).2.1⟩

end CQL.ThreeClass
