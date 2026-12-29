module

public import CQL.Math.ExpTangent
public import CQL.Math.ExpTangentObstruction
import Mathlib.RingTheory.Algebraic.Basic

/-!
## Reduction of countability to a field obstruction

Transport both generated fields through the actual inclusion of the
tuple field in the reals. The abstract obstruction is an explicit premise.
-/

open Set
namespace CQL.ExpTangent

private theorem algebraic_of_map (K : Subfield ℝ) (L : Subfield K) (a : K)
    (h : IsAlgebraic (L.map K.subtype) (a : ℝ)) : IsAlgebraic L a := by
  let f : L →+* L.map K.subtype :=
    (K.subtype.comp L.subtype).codRestrict _ fun b => (Subfield.map_mem_map K.subtype).mpr b.2
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨c, hc, hcb⟩ := Subfield.mem_map.mp b.property
    exact ⟨⟨c, hc⟩, Subtype.ext hcb⟩
  exact h.of_ringHom_of_comp_eq f K.subtype hf K.subtype.injective rfl

/-- Assuming the abstract field obstruction for the index type, only countably
many tuples can be algebraic over the given constants and their exponentials. -/
public theorem countable_exp_algebraic_locus {ι : Type*} [Fintype ι]
    (obstruction : FieldObstruction ι) (B : Set ℝ) (hB : B.Countable) :
    {u : ι → ℝ | ∀ i, IsAlgebraic
      (Subfield.closure (B ∪ range (fun j => Real.exp (u j)))) (u i)}.Countable := by
  obtain ⟨A, hA, ht⟩ := countable_exp_derivation_locus (ι := ι) B hB
  apply hA.mono
  intro u hu huA
  obtain ⟨K, x, z, D, hK, hx, hz, hD, hne, hdz⟩ := ht u huA
  let S := K.subtype ⁻¹' B
  have hS : K.subtype '' S = B := by
    apply image_preimage_eq_of_subset
    intro a ha
    have haK : a ∈ K := by
      rw [hK]
      exact Subfield.subset_closure (.inl (.inl ha))
    exact ⟨⟨a, haK⟩, rfl⟩
  have hX : K.subtype '' range x = range u := by
    rw [← range_comp, show K.subtype ∘ x = u from funext hx]
  have hZ : K.subtype '' range z = range (fun j => Real.exp (u j)) := by
    rw [← range_comp, show K.subtype ∘ z = (fun j => Real.exp (u j)) from funext hz]
  refine obstruction K S x z D ?_ hD hne ?_ hdz ?_
  · apply top_unique
    intro a _
    apply (Subfield.map_mem_map K.subtype).mp
    rw [RingHom.map_field_closure, image_union, image_union, hS, hX, hZ, ← hK]
    exact a.property
  · intro j hj
    have h : (z j : ℝ) = 0 := congrArg Subtype.val hj
    exact (Real.exp_pos (u j)).ne' ((hz j).symm.trans h)
  · intro i
    apply algebraic_of_map
    rw [RingHom.map_field_closure, image_union, hS, hZ, hx]
    exact hu i

end CQL.ExpTangent
