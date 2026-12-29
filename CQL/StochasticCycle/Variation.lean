module

public import CQL.StochasticCycle.Physical
public import CQL.Probability.EscapeNonconvergence

/-!
# Exclusion of the only stationary alternative

No hypothesis about the realization lying on the affine plane is
used. At fixed primitives the nonconvergence assertion applies to
every physical law, before choosing a sample path.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter MeasureTheory Probability
open scoped Topology
universe a i w
variable {θ : Θ} {β : Sensitivity} {V : Valuation Classes}
  {S : Type i} [Fintype S] [DecidableEq S] {U : ReducedTree S}
  {e : S ≃ Classes} {y : ℕ → Valuation S × Valuation S}

theorem selection_of_avoidance (h : FullCycle θ β V)
    (hu : ∃! v, IsSVE θ.tree β v) (hg : θ.Good) (hb : 0 < β)
    (he : EquilibriumNonconvergence.{a,i,w} θ β) : PhysicalSelection.{a,i,w} θ β :=
  physical_selection h.planar.toSourceData (he.variation hg hb hu)

theorem centered_selection (hb : (8:ℝ) < β) :
    PhysicalSelection.{a,i,w} centeredTable β :=
  physical_selection (centered_full_cycle β hb).2.planar.toSourceData
    (centeredTable_variation hb)

end CQL.Cycling.Robust
