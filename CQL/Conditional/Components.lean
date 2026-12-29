module

public import CQL.Conditional.AllFibers
public import CQL.Equilibrium.FiniteComponents
public import CQL.Equilibrium.RegularOutside

/-!
# Finitely many path components of the SVE graph

December Main Theorem 1(i). The proof separates the finitely many
exceptional slices and the slice at zero from the regular open intervals.
It counts connected and path components separately.
-/

@[expose] public section
noncomputable section
namespace CQL.Conditional
open ExpTangent Regularity Set
universe u

theorem finite_components {S : Type u} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (X04 : RealExpProjectionInput.{u}) :
    let G := {z : ℝ × Valuation S | 0 ≤ z.1 ∧ IsSVE T z.1.toNNReal z.2}
    (connectedComponentIn G '' G).Finite ∧ (pathComponentIn G '' G).Finite :=
  sve_components_finite T (finite_exceptional T X04) (exceptional_pos T)
    (fun _ hb => regular_outside T hb) (fun β _ => finite_all_fibers T X04 β)

end CQL.Conditional
