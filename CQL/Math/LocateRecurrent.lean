module

public import CQL.Math.CompactConvergence
public import CQL.Math.SeparateRegions
public import CQL.Math.InvariantTangents

/-!
# Locating the entire recurrent set

December C.2. A recurrent point admits a compact connected invariant
set inside the recurrent locus. It must stay in one of the disjoint
regions. Adding the corresponding stationary point to this invariant
set preserves the two-sided tangent condition, so uniform isolation
makes the two points equal.
-/

@[expose] public section
noncomputable section
namespace CQL.Persistence
open Filter Set Isolation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D : Set E} {F : E → E} {Φ : ℝ → E → E}

def Isolating (F : E → E) (V : Set E) : Prop :=
  ∀ K ⊆ V, IsCompact K → TangentOn F K → K.Subsingleton

theorem Forward.locate {I : Type*} (h : Forward D F Φ) (hD : IsCompact D)
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x) {U : I → Set E}
    (ho : ∀ i, IsOpen (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hs : recurrent D Φ ⊆ ⋃ i, U i)
    (hi : ∀ i, Isolating F (U i)) {z : I → E}
    (hz : ∀ i, z i ∈ U i ∧ z i ∈ D ∧ F (z i) = 0) :
    Function.Injective z ∧ range z = recurrent D Φ ∧
      ∀ i, {x ∈ U i | x ∈ D ∧ F x = 0} = {z i} := by
  have unique (i) (p : E) (hp : p ∈ recurrent D Φ) (hm : p ∈ U i) : p = z i := by
    obtain ⟨K,hk,hc,hconn,hsub,hinv,_⟩ :=
      ChainRecurrentIn.exists_compact_chain_set hp hD (h.continuous hD hf) h.maps
        (h.add hD hf) h.zero
    have hu := one_region ho hd hconn.isPreconnected (hsub.trans hs) hk hm
    have ht : TangentOn F K :=
      tangent_of_invariant hinv (fun x hx => (h.sol x (hsub hx).1).curve)
    have ht' : TangentOn F (insert (z i) K) := by
      intro x hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · refine ⟨fun _ => z i,rfl,Eventually.of_forall (fun _ => mem_insert _ _),?_⟩
        rw [(hz i).2.2]
        exact hasDerivAt_const _ _
      · obtain ⟨w,hw,hm',hd'⟩ := ht x hx
        exact ⟨w,hw,hm'.mono (fun _ h => mem_insert_of_mem _ h),hd'⟩
    exact hi i _ (insert_subset (hz i).1 hu) (hc.insert _) ht'
      (mem_insert_of_mem _ hk) (mem_insert _ _)
  have he (i) : z i ∈ recurrent D Φ := h.zero_recurrent hD hf (hz i).2.1 (hz i).2.2
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    by_contra hn
    exact disjoint_left.mp (hd hn) (hij ▸ (hz i).1) (hz j).1
  · refine Subset.antisymm (range_subset_iff.mpr he) ?_
    intro x hx
    obtain ⟨i,hx'⟩ := mem_iUnion.mp (hs hx)
    exact ⟨i,(unique i x hx hx').symm⟩
  · intro i
    apply Subset.antisymm
    · exact fun x hx => unique i x (h.zero_recurrent hD hf hx.2.1 hx.2.2) hx.1
    exact singleton_subset_iff.mpr (hz i)

end CQL.Persistence
