module

public import CQL.Projection.Expression
public import CQL.Projection.CriticalProjection

/-!
# A finite-or-interval theorem for the project term language

This proves the exact unary projection property used by the equilibrium
arguments. Arbitrary definable subsets of the real exponential field
are outside its statement.
-/

@[expose] public section
noncomputable section
namespace CQL.Projection
open CQL.RealExp Set

universe u

theorem unary_projection (I : Type u) [Fintype I] (f : Domain I → ℝ) (hf : Term f) :
    (zeroProjection f).Finite ∨ ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ zeroProjection f := by
  classical
  obtain ⟨A,hA,c,v,hc,hv,ht,hs⟩ := encode_term hf
  let _ := Fintype.ofFinite A
  obtain ⟨e,he⟩ := scalar_constraint hc hv
  rw [shadow_constraint ht hs]
  exact projection_test he (some none)

end CQL.Projection
