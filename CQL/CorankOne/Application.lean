module

public import CQL.CorankOne.Payoff
public import CQL.CorankOne.Tilt
public import CQL.CorankOne.Ranks

/-!
# Essentiality at corank at most one

December 24, Appendix B, lines 3170–3192. The support and the equilibrium
are arbitrary. Neither generic regularity nor a fold assumption occurs.
Sensitivity by itself is not used in any of the converses.
-/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open FoldIndex Degree
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

def Equivalences (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop :=
  (PayoffEssential T β v ↔ equilibriumIndex T β v ≠ 0) ∧
  (MassEssential T β v ↔ equilibriumIndex T β v ≠ 0) ∧
  (JointEssential T β v ↔ equilibriumIndex T β v ≠ 0)

theorem equivalences (hv : IsSVE T β v) (hd : corank T β v ≤ 1) :
    Equivalences T β v := by
  have hn : ∀ i : ℤ, i = 1 ∨ i = -1 → i ≠ 0 := by
    rintro _ (rfl|rfl) <;> decide
  have hp : PayoffEssential T β v → equilibriumIndex T β v ≠ 0 :=
    fun h => hn _ (payoff_unit hv hd h)
  exact ⟨⟨hp,fun h => (essential_of_index h).payoff⟩,
    ⟨fun h => hn _ (mass_unit hv hd h),fun h => (essential_of_index h).mass_only⟩,
    ⟨fun h => hp h.payoff,essential_of_index⟩⟩

theorem small_tree (hv : IsSVE T β v)
    (hs : Fintype.card S ≤ 2 ∨ Fintype.card (Menu T.support) ≤ 2) :
    Equivalences T β v := by
  apply equivalences hv
  obtain ⟨ha,hb⟩ := corank_bounds T β v hv
  obtain ⟨hc,hm⟩ := le_min_iff.mp hb
  omega

end CQL.CorankOne
