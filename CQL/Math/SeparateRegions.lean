module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Connected.Basic

/-!
# Separating a finite family of local neighborhoods

Intersect each prescribed open set with the region of strict proximity
to its center. An arbitrary connected subset of the resulting union
lies in a single member.
-/

@[expose] public section
namespace CQL.Persistence
open Set
variable {E : Type*} [MetricSpace E] {A : Set E}

theorem separate (ha : A.Finite) (V : A → Set E) (ho : ∀ i, IsOpen (V i))
    (hm : ∀ i : A, (i : E) ∈ V i) :
    ∃ U : A → Set E, (∀ i, IsOpen (U i)) ∧ (∀ i : A, (i : E) ∈ U i) ∧
      (∀ i, U i ⊆ V i) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) := by
  let _ : Finite A := ha
  let U (i : A) := V i ∩ ⋂ j : A, ⋂ _ : i ≠ j, {x : E | dist x i < dist x j}
  refine ⟨U,?_,?_,fun _ => inter_subset_left,?_⟩
  · intro i
    exact (ho i).inter (isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))
  · intro i
    refine ⟨hm i,mem_iInter.mpr fun j => mem_iInter.mpr fun h => ?_⟩
    rw [mem_ofPred_eq,dist_self]
    exact dist_pos.mpr fun e => h (Subtype.ext e)
  intro i j hij
  refine disjoint_left.mpr ?_
  intro x hx hy
  exact lt_asymm (show dist x i < dist x j from mem_iInter₂.mp hx.2 j hij)
    (show dist x j < dist x i from mem_iInter₂.mp hy.2 i hij.symm)

theorem one_region {I : Type*} {U : I → Set E} (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) {K : Set E}
    (hk : IsPreconnected K) (hs : K ⊆ ⋃ j, U j) {p : E} (hp : p ∈ K)
    {i : I} (hi : p ∈ U i) : K ⊆ U i := by
  let W := ⋃ j, ⋃ _ : i ≠ j, U j
  have hw : IsOpen W := isOpen_iUnion fun j => isOpen_iUnion fun _ => ho j
  have hdis : Disjoint (U i) W := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨j,hij,hj⟩ := mem_iUnion₂.mp hy
    exact disjoint_left.mp (hd hij) hx hj
  refine hk.subset_left_of_subset_union (ho i) hw hdis ?_ ⟨p,hp,hi⟩
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hs hx)
  by_cases h : i = j
  · exact Or.inl (h.symm ▸ hj)
  · exact Or.inr (mem_iUnion₂.mpr ⟨j,h,hj⟩)

end CQL.Persistence
