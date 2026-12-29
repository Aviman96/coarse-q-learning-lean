module

public import CQL.Ends.Classification
public import CQL.Ends.Glue

/-!
# Global shape of the unbounded components

December 24, lines 3154–3167. The arc argument proves the counts first.
A compact joining arc can then be extended along its analytic sections,
giving explicit proper rays and lines. Relative openness and closedness
show that these parametrizations cover the full components.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Direct Degree Folds Regularity ExpTangent
variable {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {c B : Sensitivity} {U : Set (ℝ × Valuation S)}
    {f g : ℝ → Valuation S} {x y : Valuation S} {q r : ChoiceProfile T.support}

omit [Fintype S] [DecidableEq S] in
private theorem proper_of_compact_over (hu : IsClosed U)
    (hc : ∀ K : Set ℝ, IsCompact K → IsCompact (U ∩ Prod.fst ⁻¹' K)) :
    IsProperMap (U.domRestrict Prod.fst) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_fst.comp continuous_subtype_val,?_⟩
  intro K hk
  have he : U.domRestrict Prod.fst ⁻¹' K =
      (Subtype.val : U → ℝ × Valuation S) ⁻¹' (U ∩ Prod.fst ⁻¹' K) := by
    ext z
    exact ⟨fun h => ⟨z.property,h⟩,fun h => h.2⟩
  rw [he]
  exact hu.isClosedEmbedding_subtypeVal.isCompact_preimage (hc K hk)

theorem graph_proper (T : ReducedTree S) :
    IsProperMap ((equilibriumGraph T).domRestrict Prod.fst) :=
  proper_of_compact_over (graph_closed T) (fun _ => compact_over T)

theorem Component.proper (hu : Component T U) :
    IsProperMap (U.domRestrict Prod.fst) :=
  proper_of_compact_over hu.closed (fun _ => hu.compact_over)

private theorem height_graph (hu : Component T U) (hc : B < c)
    (ha : AnalyticOnNhd ℝ f (Ioi (B:ℝ)))
    (hs : ∀ t > B, f t ∈ slices U t) :
    HeightGraph (equilibriumGraph T) Prod.fst (c:ℝ) (fun t => (t,f t)) := by
  refine ⟨continuousOn_id.prodMk (ha.continuousOn.mono (Ici_subset_Ioi.mpr hc)),?_,fun _ _ => rfl⟩
  intro t ht
  let β : Sensitivity := ⟨t,c.property.trans ht⟩
  have hβ : B < β := lt_of_lt_of_le hc ht
  exact hu.subgraph (hs β hβ)

/-- A joining arc cannot cross the unique point on the top slice
before it ends there. -/
private theorem one_bound {p : ℝ → ℝ × Valuation S} {d : ℝ}
    (hu : Component T U) (hp : ArcIn (equilibriumGraph T) p d)
    (h0 : p 0 ∈ U) (hstart : (p 0).1 ≤ c) (hend : p d = ((c:ℝ),x))
    (hs : slices U c = {x}) : ∀ t ∈ Icc 0 d, (p t).1 ≤ c := by
  have hsub : p '' Icc 0 d ⊆ U := by
    rw [hu.at_point h0]
    exact (isPreconnected_Icc.image _ hp.cont).subset_connectedComponentIn
      ⟨0,left_mem_Icc.mpr hp.nonneg,rfl⟩ hp.maps.image_subset
  intro t ht
  by_contra! h
  have hd : Icc 0 t ⊆ Icc 0 d := Icc_subset_Icc_right ht.2
  obtain ⟨s,hst,he⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    (continuous_fst.comp_continuousOn (hp.cont.mono hd)) ⟨hstart,h.le⟩
  have he' : (p s).1 = (c:ℝ) := he
  have hm : (p s).2 ∈ slices U c := by
    change ((c:ℝ),(p s).2) ∈ U
    rw [← he']
    exact hsub ⟨s,hd hst,rfl⟩
  rw [hs,mem_singleton_iff] at hm
  have hsd := hp.inj (hd hst) (right_mem_Icc.mpr hp.nonneg) ((Prod.ext he' hm).trans hend.symm)
  have hts : t = s := le_antisymm (ht.2.trans_eq hsd.symm) hst.2
  exact h.not_ge (hts.symm ▸ he'.le)

theorem PrincipalTail.homeomorph (hf : PrincipalTail T B f x q) (hm : MorseGraph T) :
    Nonempty (↥(principal T) ≃ₜ ↥(Ici (0:ℝ))) := by
  obtain ⟨c,hc⟩ := exists_gt B
  have hu := principal_is_component T
  have hs (t : Sensitivity) (ht : B < t) : f t ∈ slices (principal T) t := by
    rw [(hf.high _ ht).1]
    exact mem_singleton _
  have hor : (0,assessment T 0 0) ∈ principal T := mem_connectedComponentIn (origin_mem T)
  obtain ⟨p,d,hp,h0,h1⟩ := linked_of_local hu.connected.2 hu.subgraph
    (graph_linked hm) hor (hs c hc)
  have hle := one_bound hu hp (h0.symm ▸ hor) (by rw [h0]; exact c.property) h1
    (hf.high _ hc).1
  obtain ⟨l,hl,hl0,_⟩ := hp.attach (height_graph hu hc hf.analytic hs) h1 hle
  have he := hl0.trans h0
  have hx : LocalParameter (equilibriumGraph T) (l 0) Prod.fst := by
    rw [he]
    exact regular_parameter (origin_mem T)
      (by simpa using regular_zero T _ ((isSVE_zero_iff T (assessment T 0 0)).mpr rfl))
  have h := hl.ray continuous_fst (graph_parameter hm) (by rw [he]) (fun _ hy => hy.1) hx
  rw [he] at h
  exact h

theorem PairedTail.homeomorph (hf : PairedTail T U B f g x y q r)
    (hu : Component T U) (hm : MorseGraph T)
    (hb : IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ)) :
    Nonempty (↥U ≃ₜ ℝ) := by
  obtain ⟨c,hc⟩ := exists_gt B
  have hleft := height_graph hu hc hf.analytic.1 (fun _ ht => (hf.points ht).1)
  have hright := height_graph hu hc hf.analytic.2 (fun _ ht => (hf.points ht).2)
  obtain ⟨hv,hw⟩ := hf.points hc
  obtain ⟨p,d,hp,h0,h1⟩ := linked_of_local hu.connected.2 hu.subgraph
    (graph_linked hm) hv hw
  have hle := (hp.below continuous_fst (tail_parameter hb hc)
    (congrArg Prod.fst h0) (congrArg Prod.fst h1)).1
  obtain ⟨l,hl,hl0,hsep⟩ := hp.attach hright h1 hle
  have hdis : ∀ s > (c:ℝ), ∀ t ≥ 0, (s,f s) ≠ l t := by
    intro s hs t ht he
    rcases hsep t ht with h | ⟨u,_,h⟩
    · rw [← he] at h
      exact hs.not_ge h
    have e : (s,f s) = (u,g u) := he.trans h
    have e' : s = u := congrArg Prod.fst e
    subst u
    let β : Sensitivity := ⟨s,c.property.trans hs.le⟩
    have hβ : B < β := hc.trans hs
    exact (hf.high β hβ).1 (congrArg Prod.snd e)
  obtain ⟨a,ha,ha0⟩ := hl.prepend hleft (hl0.trans h0) hdis
  have h := ha.line continuous_fst (graph_parameter hm)
  rw [ha0,hl0,h0,← hu.at_point hv] at h
  exact h

structure Shape (T : ReducedTree S) : Prop where
  proper : IsProperMap ((equilibriumGraph T).domRestrict Prod.fst)
  proper_components : ∀ U, Component T U → IsProperMap (U.domRestrict Prod.fst)
  half_line : Nonempty (↥(principal T) ≃ₜ ↥(Ici (0:ℝ)))
  line : ∀ U, Component T U → U ≠ principal T → ¬ IsCompact U → Nonempty (↥U ≃ₜ ℝ)

theorem shape (hm : MorseGraph T) : Shape T := by
  obtain ⟨B,n,_,b,a,p,hc⟩ := tails hm
  obtain ⟨_,hi,_⟩ := hc.principal
  refine ⟨graph_proper T,fun _ hu => hu.proper,hi.homeomorph hm,?_⟩
  intro U hu ho hn
  obtain ⟨_,⟨_,hp⟩,_⟩ := hc.other U hu ho
    (fun h => hn (hu.compact_iff.mpr (hu.bounded_iff.mp h)))
  exact hp.homeomorph hu hm hc.last

end CQL.Ends
