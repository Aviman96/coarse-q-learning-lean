module

public import CQL.Math.LogDegreeContract

/-!
# Logarithmic differential relation tested at a transcendental element

The coefficient of the exact differential must vanish. The remaining
integral relation in the constant field detects every monomial equal
to the chosen transcendental element.
-/

@[expose] public section
namespace CQL.ExpTangent

def LogarithmicRelation (ι : Type*) [Fintype ι] : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (C : Subfield K)
    (t : K) (b : C) (c : ι → C) (z : ι → K),
    (⊤ : IntermediateField C K).FG → Transcendental C t → (∀ i, z i ≠ 0) →
    (∀ δ : Derivation C K K, (b : K) * δ t = ∑ i, (c i : K) * (δ (z i) / z i)) →
    ∃ n : ι → ℤ, b = 0 ∧ (∑ i, (n i : C) * c i) = 0 ∧
      ∀ a : ι → ℤ, (∏ i, z i ^ a i) = t → (∑ i, a i * n i) ≠ 0

end CQL.ExpTangent
