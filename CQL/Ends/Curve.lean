module

public import CQL.Ends.Truncation
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Proper line and ray parametrizations of components

A continuous injective curve in local real coordinates sweeps out a
relative neighborhood of each interior point. At a boundary point it
suffices to have a nonnegative coordinate vanishing there. Properness
then gives both closedness and continuity of the inverse.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Filter Topology
open scoped Topology
variable {X : Type*} [TopologicalSpace X] {G : Set X} {D : Set ℝ}
    {f : ℝ → X} {h : X → ℝ} {t : ℝ}

structure ProperCurve (G : Set X) (D : Set ℝ) (f : ℝ → X) (h : X → ℝ) : Prop where
  cont : ContinuousOn f D
  inj : InjOn f D
  maps : MapsTo f D G
  bound : ∀ b : ℝ, ∃ d : ℝ, ∀ t ∈ D, h (f t) ≤ b → t ∈ Icc (-d) d

namespace ProperCurve

private theorem interior (hf : ProperCurve G D f h) (ht : D ∈ 𝓝 t)
    {u : X → ℝ} (hu : LocalParameter G (f t) u) :
    ∀ᶠ y in 𝓝 (f t), y ∈ G → y ∈ f '' D := by
  obtain ⟨W,hw,hc,hi⟩ := hu
  obtain ⟨a,b,ht',hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem ht ((hf.cont.continuousAt ht).preimage_mem_nhds hw))
  obtain ⟨ha,hb⟩ := Icc_mem_nhds_iff.mp hn
  have hd : Icc a b ⊆ D := hs.trans inter_subset_left
  have hm : MapsTo f (Icc a b) (G ∩ W) := fun _ hx => ⟨hf.maps (hd hx),(hs hx).2⟩
  have hcont := hc.comp (hf.cont.mono hd) (fun _ hx => (hm hx).2)
  have hinj := hi.comp (hf.inj.mono hd) hm
  have hab := (ha.trans hb).le
  have hx := left_mem_Icc.mpr hab
  have hy := right_mem_Icc.mpr hab
  have hn' : (u ∘ f) '' Icc a b ∈ 𝓝 (u (f t)) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' hab hinj with h | h
    · exact mem_of_superset (Icc_mem_nhds (h hx ht' ha) (h ht' hy hb))
        (isPreconnected_Icc.intermediate_value hx hy hcont)
    exact mem_of_superset (Icc_mem_nhds (h ht' hy hb) (h hx ht' ha))
      (isPreconnected_Icc.intermediate_value hy hx hcont)
  filter_upwards [hw,(hc.continuousAt hw).preimage_mem_nhds hn'] with y hyw hyu hyg
  obtain ⟨s,hsa,hsy⟩ := hyu
  exact ⟨s,hd hsa,hi (hm hsa) ⟨hyg,hyw⟩ hsy⟩

private theorem boundary (hf : ProperCurve G (Ici 0) f h) (h0 : h (f 0) = 0)
    (hn : ∀ p ∈ G, 0 ≤ h p) (hu : LocalParameter G (f 0) h) :
    ∀ᶠ y in 𝓝 (f 0), y ∈ G → y ∈ f '' Ici 0 := by
  obtain ⟨W,hw,hc,hi⟩ := hu
  obtain ⟨A,ha,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hf.cont _ (mem_Ici.mpr le_rfl)).preimage_mem_nhdsWithin hw)
  obtain ⟨l,r,⟨hl,hr⟩,har⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  obtain ⟨b,hb,hbr⟩ := exists_between hr
  have hd : Icc 0 b ⊆ Ici 0 := Icc_subset_Ici_self
  have hm : MapsTo f (Icc 0 b) (G ∩ W) := fun _ hx =>
    ⟨hf.maps (hd hx),hs ⟨har (Icc_subset_Ioo hl hbr hx),hd hx⟩⟩
  have hx := left_mem_Icc.mpr hb.le
  have hy := right_mem_Icc.mpr hb.le
  have hlt : h (f 0) < h (f b) := lt_of_le_of_ne (h0.le.trans (hn _ (hm hy).1))
    (fun e => hb.ne (hf.inj (hd hx) (hd hy) (hi (hm hx) (hm hy) e)))
  have ht := hc.comp (hf.cont.mono hd) (fun _ hz => (hm hz).2)
  filter_upwards [hw,(hc.continuousAt hw).preimage_mem_nhds (Iio_mem_nhds hlt)] with y hyw hyh hyg
  have hy' : h y ∈ Icc (h (f 0)) (h (f b)) :=
    ⟨h0.le.trans (hn _ hyg),le_of_lt hyh⟩
  obtain ⟨s,hsa,hsy⟩ := isPreconnected_Icc.intermediate_value hx hy ht hy'
  exact ⟨s,hd hsa,hi (hm hsa) ⟨hyg,hyw⟩ hsy⟩

variable [T2Space X] [CompactlyCoherentSpace X]

theorem embedding (hf : ProperCurve G D f h) (hd : IsClosed D) (hh : Continuous h) :
    IsClosedEmbedding (D.domRestrict f) := by
  have hp : IsProperMap (D.domRestrict f) := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hf.cont.domRestrict,?_⟩
    intro K hk
    obtain ⟨b,hb⟩ := hk.bddAbove_image hh.continuousOn
    obtain ⟨d,hbound⟩ := hf.bound b
    refine (hd.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_Icc (a := -d) (b := d))).of_isClosed_subset
      (hk.isClosed.preimage hf.cont.domRestrict) ?_
    exact fun x hx => hbound x x.property (hb (mem_image_of_mem h hx))
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hf.cont.domRestrict hf.inj.injective
    hp.isClosedMap

private theorem parametrizes (hf : ProperCurve G D f h) (hd : IsClosed D) (hh : Continuous h)
    (hc : IsPreconnected D) (ht : t ∈ D)
    (ho : ∀ s ∈ D, ∀ᶠ y in 𝓝 (f s), y ∈ G → y ∈ f '' D) :
    Nonempty (↥(connectedComponentIn G (f t)) ≃ₜ ↥D) := by
  have he := hf.embedding hd hh
  have hclosed : IsClosed (f '' D) := by rw [← range_domRestrict]; exact he.isClosed_range
  have hx := mem_image_of_mem f ht
  have heq : range (D.domRestrict f) = connectedComponentIn G (f t) := by
    rw [range_domRestrict]
    refine Subset.antisymm
      ((hc.image f hf.cont).subset_connectedComponentIn hx hf.maps.image_subset) ?_
    intro z hz
    refine ((isPreconnected_connectedComponentIn).induction₂
      (fun p q => p ∈ f '' D ↔ q ∈ f '' D) ?_ (fun _ _ _ _ _ _ => Iff.trans)
      (fun _ _ _ _ => Iff.symm) (mem_connectedComponentIn (hf.maps ht)) hz).mp hx
    intro p _
    by_cases hpf : p ∈ f '' D
    · obtain ⟨s,hs,rfl⟩ := hpf
      filter_upwards [(ho s hs).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q hq hq'
      exact iff_of_true ⟨_,hs,rfl⟩ (hq (connectedComponentIn_subset _ _ hq'))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hpf)] with q hq
    exact iff_of_false hpf hq
  exact ⟨(he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr heq)).symm⟩

theorem line (hf : ProperCurve G univ f h) (hh : Continuous h)
    (hu : ∀ p ∈ G, ∃ u, LocalParameter G p u) :
    Nonempty (↥(connectedComponentIn G (f 0)) ≃ₜ ℝ) := by
  have ho (s : ℝ) (_ : s ∈ (univ : Set ℝ)) :
      ∀ᶠ y in 𝓝 (f s), y ∈ G → y ∈ f '' univ := by
    obtain ⟨_,hp⟩ := hu _ (hf.maps (mem_univ s))
    exact hf.interior univ_mem hp
  obtain ⟨e⟩ := hf.parametrizes isClosed_univ hh isPreconnected_univ (mem_univ 0) ho
  exact ⟨e.trans (Homeomorph.Set.univ ℝ)⟩

theorem ray (hf : ProperCurve G (Ici 0) f h) (hh : Continuous h)
    (hu : ∀ p ∈ G, ∃ u, LocalParameter G p u) (h0 : h (f 0) = 0)
    (hn : ∀ p ∈ G, 0 ≤ h p) (hp : LocalParameter G (f 0) h) :
    Nonempty (↥(connectedComponentIn G (f 0)) ≃ₜ ↥(Ici (0:ℝ))) := by
  refine hf.parametrizes isClosed_Ici hh isPreconnected_Ici (mem_Ici.mpr le_rfl) ?_
  intro s hs
  rcases (show 0 ≤ s from hs).eq_or_lt with he | hlt
  · subst s
    exact hf.boundary h0 hn hp
  obtain ⟨_,hx⟩ := hu _ (hf.maps hs)
  exact hf.interior (Ici_mem_nhds hlt) hx

end ProperCurve
end CQL.Ends
