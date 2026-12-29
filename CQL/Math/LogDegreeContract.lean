module

public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Univariate degree calculation used in the field obstruction

The two identities arise after summing over conjugate extensions.
The same integers occur in both. The sign convention is numerator
degree minus denominator degree. This file only fixes the interface.
-/

@[expose] public section
namespace CQL.ExpTangent

def RationalDegree (ι : Type*) [Fintype ι] : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [CharZero F] [CharZero L] [Algebra F L]
    (δ : Derivation ℤ L L) (t : L) (b : F) (c : ι → F) (y : ι → L),
    Transcendental F t → δ t = 1 → (∀ r : F, δ (algebraMap F L r) = 0) →
    (∀ i, y i ≠ 0) → (∀ i, y i ∈ IntermediateField.adjoin F ({t} : Set L)) →
    algebraMap F L b = ∑ i, algebraMap F L (c i) * (δ (y i) / y i) →
    ∃ n : ι → ℤ, b = 0 ∧ (∑ i, (n i : F) * c i) = 0 ∧
      ∀ (a : ι → ℤ) (m : ℕ), (∏ i, y i ^ a i) = t ^ m → (∑ i, a i * n i) = (m : ℤ)

end CQL.ExpTangent
