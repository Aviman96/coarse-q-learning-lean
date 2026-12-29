module

public import CQL.Conditional.Components
public import CQL.Equilibrium.ComponentPaths

/-!
# Connected components of the full SVE graph are path connected

December B.1(ii). The equality holds also in the exceptional fibers.
Both finiteness inputs use the same explicit projection premise.
-/

@[expose] public section
noncomputable section
namespace CQL.Conditional
open ExpTangent Regularity Set
universe u

theorem connected_components {S : Type u} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (X04 : RealExpProjectionInput.{u}) :
    let G := {z : ℝ × Valuation S | 0 ≤ z.1 ∧ IsSVE T z.1.toNNReal z.2}
    (connectedComponentIn G '' G).Finite ∧
      ∀ z ∈ G, pathComponentIn G z = connectedComponentIn G z :=
  ⟨(finite_components T X04).1,
    sve_pathComponentIn_eq T (finite_exceptional T X04) (exceptional_pos T)
      (fun _ hb => regular_outside T hb) (fun β _ => finite_all_fibers T X04 β)⟩

end CQL.Conditional
