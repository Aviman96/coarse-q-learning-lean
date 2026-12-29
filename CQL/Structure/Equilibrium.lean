module

public import CQL.Structure.Fixed
public import CQL.Structure.Generic

/-!
# December 24, Theorem B.1

The fixed tree is unrestricted. Genericity in the last two conjuncts
concerns parameter tables for the same menu support.
-/

@[expose] public section
noncomputable section
namespace CQL.Structure
open Folds Set Filter MeasureTheory
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem equilibrium_structure (T : ReducedTree S) :
    Fixed T ∧
    Generically (fun p : Parameters T.support => Generic ⟨T.support,p⟩) ∧
    ∀ m : PositiveSimplex (Menu T.support),
      ∃ U ∈ _root_.residual (Incidence T.support → ℝ), volume Uᶜ = 0 ∧
        ∀ π ∈ U, Generic ⟨T.support,table m π⟩ :=
  ⟨fixed T,item_three T.support⟩

end CQL.Structure
