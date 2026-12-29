module

public import CQL.Dynamics.NegativeExpansion

/-!
# Counting the negative orientations

Compare distinct valuations via the image of the relevant finite
subtype. A positive index is not asserted to imply stability.
-/

@[expose] public section
noncomputable section
namespace CQL.HighSingleton
open CQL.Regularity Set

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

def expandingEquilibria : Set (Valuation S) :=
  {v | IsSVE T β v ∧ Expanding T β v}

theorem count_at_hyperbolic (hh : ∀ v, IsSVE T β v →
    HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)))
    {E : Set (Valuation S)} (hs : ∀ v ∈ E, StableAt T β v) (n : ℕ) (hn : n ≤ E.ncard) :
    n - 1 ≤ (expandingEquilibria T β).ncard ∧ 2 * n - 1 ≤ (sveSet T β).ncard := by
  classical
  have hr := regular_of_hyperbolic T β hh
  have hf := finite_of_regular T hr
  let _ := hf.fintype
  let p := fun i : ↥(sveSet T β) => 0 < orientationDet T β i
  let P := Finset.univ.filter p
  let N := Finset.univ.filter fun i => ¬ p i
  let val := fun i : ↥(sveSet T β) => i.val
  have pos : P.card = N.card + 1 :=
    (CQL.Orientation.signed_partition p (signed_sum T β hr)).1
  have add : P.card + N.card = (sveSet T β).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (Finset.card_filter_add_card_filter_not p).trans Finset.card_univ
  have hw (A : Finset ↥(sveSet T β)) : (val '' (A : Set _)).ncard = A.card := by
    rw [Set.ncard_image_of_injective _ (show Function.Injective val from Subtype.val_injective)]
    exact Set.ncard_coe_finset _
  have sub : E ⊆ val '' (P : Set _) := by
    intro v hv
    have hs' := hs v hv
    exact ⟨⟨v, hs'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      positive_of_stable T β v hs' (hh v hs'.1)⟩, rfl⟩
  have sub' : val '' (N : Set _) ⊆ expandingEquilibria T β := by
    rintro _ ⟨v, hv, rfl⟩
    have hp : ¬ 0 < orientationDet T β v := (Finset.mem_filter.mp hv).2
    have hd := lt_of_le_of_ne (le_of_not_gt hp) (orientation_ne T β (hr _ v.property))
    exact ⟨v.property, expands_of_negative T β v hd⟩
  have hp : n ≤ P.card := by
    rw [← hw P]
    exact hn.trans (ncard_le_ncard sub (P.finite_toSet.image val))
  have hg : (expandingEquilibria T β).Finite := hf.subset (fun _ hx => hx.1)
  have he : N.card ≤ (expandingEquilibria T β).ncard := by
    rw [← hw N]
    exact ncard_le_ncard sub' hg
  omega

end CQL.HighSingleton
