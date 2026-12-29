module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Derivation.Basic

/-!
## A differential-algebra obstruction

Interface for the separate field argument in Steps 2–3 of the alternative
countability proof for December B.1(i). The index type is fixed here.
The intended theorem assumes it finite. There is no exponential function,
topology or countability assumption in this predicate.
-/

namespace CQL.ExpTangent

/-- An obstruction to a nonconstant solution of a system of logarithmic
derivative equations with all primitives algebraic over the field generated
by the given constants and the arguments of the logarithmic derivatives. -/
@[expose] public def FieldObstruction (ι : Type*) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (B : Set K) (x z : ι → K) (D : Derivation ℚ K K),
    Subfield.closure (B ∪ Set.range x ∪ Set.range z) = ⊤ →
    (∀ a ∈ B, D a = 0) →
    (∃ i, D (x i) ≠ 0) →
    (∀ i, z i ≠ 0) →
    (∀ i, D (z i) = z i * D (x i)) →
    (∀ i, IsAlgebraic (Subfield.closure (B ∪ Set.range z)) (x i)) →
    False

end CQL.ExpTangent
