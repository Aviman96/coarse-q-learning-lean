module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Data.Set.Card
import Mathlib.Topology.Separation.Hausdorff

/-!
# Exhaustion by finitely many local graphs

The compactness argument for December B.1(i), lines 2878–2881, also applies
to simultaneous changes of the parameters and sensitivity in C.3. We use
upper hemicontinuity only at the reference point. No ordering of the roots or
nondegeneracy of a bounding box is required.
-/

@[expose] public section

namespace CQL.Regularity.Continuation
open Filter Set
open scoped Topology

variable {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
  {F : X → Set V} {x : X}

/-- A common compact bound in a neighborhood suffices for upper hemicontinuity. -/
theorem upper_of_closed {K : Set V} (hK : IsCompact K)
    (hbound : ∀ᶠ y in 𝓝 x, F y ⊆ K)
    (hclosed : IsClosed {z : X × V | z.2 ∈ F z.1}) :
    UpperHemicontinuousAt F x := by
  apply UpperHemicontinuousAt.of_forall_isOpen
  intro U ho h
  have hc : IsCompact (K \ U) := hK.diff ho
  have hsub : {x} ×ˢ (K \ U) ⊆ {z : X × V | z.2 ∈ F z.1}ᶜ := by
    rintro ⟨y,v⟩ ⟨hy,_,hv⟩ hmem
    have e : y = x := hy
    subst y
    exact hv (h hmem)
  obtain ⟨W,B,hW,_,hx,hB,hWB⟩ :=
    generalized_tube_lemma isCompact_singleton hc hclosed.isOpen_compl hsub
  filter_upwards [hW.mem_nhds (hx (mem_singleton x)), hbound] with y hy hb
  intro v hv
  by_contra hn
  exact hWB (show (y,v) ∈ W ×ˢ B from ⟨hy,hB ⟨hb hv,hn⟩⟩) hv

/-- Turn graph uniqueness at one point into uniqueness in a fixed open set. -/
theorem local_graph {v : V} {b : X → V} (hb : b x = v) (hc : ContinuousAt b x)
    (hg : ∀ᶠ z : X × V in 𝓝 (x,v), z.2 ∈ F z.1 ↔ b z.1 = z.2) :
    ∃ U : Set V, IsOpen U ∧ v ∈ U ∧ ∀ᶠ y in 𝓝 x, U ∩ F y = {b y} := by
  obtain ⟨W,hW,B,hB,h⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨U,hU,ho,hv⟩ := mem_nhds_iff.mp hB
  refine ⟨U,ho,hv,?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, b y ∈ U := hc.preimage_mem_nhds (ho.mem_nhds (hb.symm ▸ hv))
  filter_upwards [hW,hnear] with y hy hu
  have iff (w : V) (hw : w ∈ U) : w ∈ F y ↔ b y = w :=
    h (show (y,w) ∈ W ×ˢ B from ⟨hy,hU hw⟩)
  ext w
  rw [mem_singleton_iff]
  exact ⟨fun hw => ((iff w hw.1).mp hw.2).symm, by
    rintro rfl
    exact ⟨hu,(iff _ hu).mpr rfl⟩⟩

/-- Label each branch by the root it continues. A single neighborhood works for
all labels, excludes collisions and excludes roots outside every local graph. -/
theorem exhaust [T2Space V] (hF : UpperHemicontinuousAt F x) (hfin : (F x).Finite)
    (b : ↥(F x) → X → V) (hb : ∀ i, b i x = i) (hc : ∀ i, ContinuousAt (b i) x)
    (hg : ∀ i, ∀ᶠ z : X × V in 𝓝 (x,(i : V)), z.2 ∈ F z.1 ↔ b i z.1 = z.2) :
    ∀ᶠ y in 𝓝 x, Function.Injective (fun i => b i y) ∧
      range (fun i => b i y) = F y ∧ (F y).Finite ∧ (F y).ncard = (F x).ncard := by
  let _ : Finite ↥(F x) := hfin
  choose U ho hu he using fun i => local_graph (F := F) (hb i) (hc i) (hg i)
  have hcover : F x ⊆ ⋃ i, U i :=
    fun v hv => mem_iUnion.mpr ⟨⟨v,hv⟩,hu ⟨v,hv⟩⟩
  have hsep : ∀ᶠ y in 𝓝 x, ∀ i j, b i y = b j y → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ _ => h
    · have hne : b i x ≠ b j x := by rw [hb,hb]; exact fun e => h (Subtype.ext e)
      exact ((ContinuousAt.ne_iff_eventually_ne (hc i) (hc j)).mp hne).mono
        fun _ hn e => (hn e).elim
  filter_upwards [hF.forall_isOpen _ (isOpen_iUnion ho) hcover,
    eventually_all.mpr he,hsep] with y hy hloc hs
  have hi : Function.Injective (fun i => b i y) := fun i j => hs i j
  have hr : range (fun i => b i y) = F y := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      have hm : b i y ∈ U i ∩ F y := (hloc i).symm ▸ mem_singleton _
      exact hm.2
    · intro hv
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hy hv)
      have hm : v ∈ U i ∩ F y := ⟨hi,hv⟩
      rw [hloc,mem_singleton_iff] at hm
      exact ⟨i,hm.symm⟩
  refine ⟨hi,hr,?_,?_⟩
  · rw [← hr]
    exact finite_range _
  · rw [← hr,ncard_range_of_injective hi,Nat.card_coe_set_eq]

end CQL.Regularity.Continuation
