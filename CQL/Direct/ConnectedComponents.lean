module

public import CQL.Direct.Components
public import CQL.Equilibrium.ComponentPaths

/-!
# The connected components of the full SVE graph are path connected

Both finiteness inputs follow from the direct projection theorem.
The equality includes the exceptional fibers.
-/

@[expose] public section
noncomputable section
namespace CQL.Direct
open ExpTangent Regularity Set
universe u

theorem connected_components {S : Type u} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) :
    let G := {z : ℝ × Valuation S | 0 ≤ z.1 ∧ IsSVE T z.1.toNNReal z.2}
    (connectedComponentIn G '' G).Finite ∧
      ∀ z ∈ G, pathComponentIn G z = connectedComponentIn G z :=
  ⟨(finite_components T).1,
    sve_pathComponentIn_eq T (finite_exceptional T) (exceptional_pos T)
      (fun _ hb => regular_outside T hb) (fun β _ => finite_all_fibers T β)⟩

end CQL.Direct
