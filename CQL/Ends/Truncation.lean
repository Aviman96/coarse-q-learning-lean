module

public import CQL.Ends.Arc

/-!
# At most two high points of one component at a regular level

Let the space have local injective real coordinates. Suppose the
height itself is such a coordinate at and above a level c. A compact
injective arc between distinct points at c has height strictly below c
except at its endpoints. Its image is relatively open and closed in
the sublevel set. Two such arcs issuing from the same point must
therefore have the same endpoints. This argument also allows boundary
points of the space.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X] {G : Set X}
    {f : ℝ → X} {r t : ℝ} {h : X → ℝ} {c : ℝ}

/-- Only local injectivity of the coordinate on the space is needed. -/
def LocalParameter (G : Set X) (p : X) (u : X → ℝ) : Prop :=
  ∃ U ∈ 𝓝 p, ContinuousOn u U ∧ InjOn u (G ∩ U)

namespace ArcIn

private theorem small (hf : ArcIn G f r) (ht : t ∈ Icc 0 r) {U : Set X}
    (hu : U ∈ 𝓝 (f t)) :
    ∃ a b, t ∈ Icc a b ∧ Icc a b ⊆ Icc 0 r ∧
      (0 < t → a < t) ∧ (t < r → t < b) ∧ MapsTo f (Icc a b) (G ∩ U) := by
  obtain ⟨V,hv,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hf.cont t ht).preimage_mem_nhdsWithin hu)
  obtain ⟨l,u,⟨hlt,htu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  obtain ⟨x,hlx,hxt⟩ := exists_between hlt
  obtain ⟨y,hty,hyu⟩ := exists_between htu
  have hI : Icc (max 0 x) (min r y) ⊆ Icc 0 r :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  refine ⟨_,_,⟨max_le ht.1 hxt.le,le_min ht.2 hty.le⟩,hI,
    fun h => max_lt h hxt,fun h => lt_min h hty,?_⟩
  intro s hs
  have he : s ∈ Ioo l u :=
    Icc_subset_Ioo (hlx.trans_le (le_max_right _ _)) ((min_le_right _ _).trans_lt hyu) hs
  exact ⟨hf.maps (hI hs),hsub ⟨hlu he,hI hs⟩⟩

private theorem straddles (hf : ArcIn G f r) (ht : t ∈ Ioo 0 r)
    {u : X → ℝ} {U : Set X} (hu : U ∈ 𝓝 (f t)) (hc : ContinuousOn u U)
    (hi : InjOn u (G ∩ U)) :
    ∃ a b, Icc a b ⊆ Icc 0 r ∧ MapsTo f (Icc a b) (G ∩ U) ∧
      (u ∘ f) '' Icc a b ∈ 𝓝 (u (f t)) := by
  obtain ⟨a,b,ht',hs,ha,hb,hm⟩ := hf.small (Ioo_subset_Icc_self ht) hu
  have hab := ht'.1.trans ht'.2
  have hx := left_mem_Icc.mpr hab
  have hy := right_mem_Icc.mpr hab
  have hcont := hc.comp (hf.cont.mono hs) (fun _ hz => (hm hz).2)
  have hinj := hi.comp (hf.inj.mono hs) hm
  refine ⟨a,b,hs,hm,?_⟩
  rcases hcont.strictMonoOn_of_injOn_Icc' hab hinj with h | h
  · exact mem_of_superset (Icc_mem_nhds (h hx ht' (ha ht.1)) (h ht' hy (hb ht.2)))
      (isPreconnected_Icc.intermediate_value hx hy hcont)
  exact mem_of_superset (Icc_mem_nhds (h ht' hy (hb ht.2)) (h hx ht' (ha ht.1)))
    (isPreconnected_Icc.intermediate_value hy hx hcont)

private theorem not_max (hf : ArcIn G f r) (ht : t ∈ Ioo 0 r)
    (hu : LocalParameter G (f t) h) : ¬ IsMaxOn (h ∘ f) (Icc 0 r) t := by
  obtain ⟨U,hu,hc,hi⟩ := hu
  obtain ⟨a,b,hs,_,ho⟩ := hf.straddles ht hu hc hi
  obtain ⟨l,v,⟨hlt,htv⟩,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
  obtain ⟨w,htw,hwv⟩ := exists_between htv
  obtain ⟨s,hsa,hsw⟩ := hv ⟨hlt.trans htw,hwv⟩
  intro hm
  exact htw.not_ge (hsw ▸ hm (hs hsa) : w ≤ h (f t))

/-- A maximum of height at or above the two endpoints can only occur
at an endpoint. -/
theorem below (hf : ArcIn G f r)
    (hh : Continuous h) (hr : ∀ p ∈ G, c ≤ h p → LocalParameter G p h)
    (h0 : h (f 0) = c) (h1 : h (f r) = c) :
    (∀ s ∈ Icc 0 r, h (f s) ≤ c) ∧ ∀ s ∈ Ioo 0 r, h (f s) < c := by
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hf.nonneg)
    (hh.comp_continuousOn hf.cont)
  have hcs : c ≤ h (f s) := h0 ▸ (hm (left_mem_Icc.mpr hf.nonneg) : h (f 0) ≤ h (f s))
  have he : h (f s) = c := by
    rcases hs.1.eq_or_lt with h | h
    · exact h ▸ h0
    rcases hs.2.eq_or_lt with k | k
    · exact k.symm ▸ h1
    exact (hf.not_max ⟨h,k⟩ (hr _ (hf.maps hs) hcs) hm).elim
  have hle (t : ℝ) (ht : t ∈ Icc 0 r) : h (f t) ≤ c := le_trans (hm ht) he.le
  refine ⟨hle,fun t ht => lt_of_not_ge fun hge => ?_⟩
  exact hf.not_max ht (hr _ (hf.maps (Ioo_subset_Icc_self ht)) hge)
    fun s hs => (hle s hs).trans hge

private theorem end_image (hf : ArcIn G f r) (hr : 0 < r)
    (ht : t ∈ Icc 0 r) (ht' : h (f t) = c)
    (hle : ∀ s ∈ Icc 0 r, h (f s) ≤ c)
    {U : Set X} (hu : U ∈ 𝓝 (f t)) (hc : ContinuousOn h U)
    (hi : InjOn h (G ∩ U)) :
    ∃ a b, Icc a b ⊆ Icc 0 r ∧ MapsTo f (Icc a b) (G ∩ U) ∧
      ∀ᶠ y in 𝓝 (f t), h y ≤ c → h y ∈ (h ∘ f) '' Icc a b := by
  obtain ⟨a,b,ht'',hs,ha,hb,hm⟩ := hf.small ht hu
  have hab := ht''.1.trans ht''.2
  have hne : ∃ s ∈ Icc a b, s ≠ t := by
    rcases lt_or_ge 0 t with hx | hx
    · exact ⟨a,left_mem_Icc.mpr hab,(ha hx).ne⟩
    exact ⟨b,right_mem_Icc.mpr hab,(hb (hx.trans_lt hr)).ne'⟩
  obtain ⟨s,hsa,hst⟩ := hne
  have hcont := hc.comp (hf.cont.mono hs) (fun _ hz => (hm hz).2)
  have hlt : h (f s) < h (f t) := lt_of_le_of_ne ((hle _ (hs hsa)).trans ht'.ge)
    (fun he => hst (hf.inj (hs hsa) ht (hi (hm hsa) (hm ht'') he)))
  refine ⟨a,b,hs,hm,?_⟩
  filter_upwards [(hc.continuousAt hu).preimage_mem_nhds (Ioi_mem_nhds hlt)] with y hy
  exact fun hcy => isPreconnected_Icc.intermediate_value hsa ht'' hcont
    ⟨le_of_lt (show h (f s) < h y from hy),hcy.trans ht'.ge⟩

/-- All points of the arc, even the endpoints, are interior relative
to the sublevel set. -/
theorem open_below (hf : ArcIn G f r) (hr : 0 < r) (ht : t ∈ Icc 0 r)
    (hu : ∀ p ∈ G, ∃ u, LocalParameter G p u)
    (hp : ∀ p ∈ G, c ≤ h p → LocalParameter G p h)
    (h0 : h (f 0) = c) (h1 : h (f r) = c)
    (hle : ∀ s ∈ Icc 0 r, h (f s) ≤ c) :
    ∀ᶠ y in 𝓝 (f t), y ∈ G → h y ≤ c → y ∈ f '' Icc 0 r := by
  by_cases hm : h (f t) = c
  · obtain ⟨U,hU,hc,hi⟩ := hp _ (hf.maps ht) hm.ge
    obtain ⟨a,b,hs,hg,he⟩ := hf.end_image hr ht hm hle hU hc hi
    filter_upwards [hU,he] with y hy he'
    intro hyg hcy
    obtain ⟨s,hsa,hsy⟩ := he' hcy
    exact ⟨s,hs hsa,hi (hg hsa) ⟨hyg,hy⟩ hsy⟩
  obtain ⟨u,U,hU,hc,hi⟩ := hu _ (hf.maps ht)
  have ht' : t ∈ Ioo 0 r := ⟨lt_of_le_of_ne ht.1 (fun e => hm (e ▸ h0)),
    lt_of_le_of_ne ht.2 (fun e => hm (e.symm ▸ h1))⟩
  obtain ⟨a,b,hs,hg,he⟩ := hf.straddles ht' hU hc hi
  filter_upwards [hU,(hc.continuousAt hU).preimage_mem_nhds he] with y hy he'
  intro hyg _
  obtain ⟨s,hsa,hsy⟩ := he'
  exact ⟨s,hs hsa,hi (hg hsa) ⟨hyg,hy⟩ hsy⟩

end ArcIn

variable [T2Space X]

/-- A precise upper bound without classifying general one-manifolds.
Two different points of a component on the level exhaust that slice. -/
theorem at_most_two {A : Set X} (hc : IsPreconnected A) (ha : A ⊆ G)
    (hl : ∀ p ∈ G, ∀ᶠ q in 𝓝 p, q ∈ G → Linked G p q)
    (hu : ∀ p ∈ G, ∃ u, LocalParameter G p u)
    (hh : Continuous h) (hp : ∀ p ∈ G, c ≤ h p → LocalParameter G p h)
    {x y z : X} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hne : x ≠ y)
    (hcx : h x = c) (hcy : h y = c) (hcz : h z = c) : z = x ∨ z = y := by
  obtain ⟨f,r,hf,hx',hy'⟩ := linked_of_local hc ha hl hx hy
  obtain ⟨g,s,hg,hx'',hz'⟩ := linked_of_local hc ha hl hx hz
  have hr : 0 < r := lt_of_le_of_ne hf.nonneg fun e =>
    hne (hx'.symm.trans ((congrArg f e).trans hy'))
  have h0 := (congrArg h hx').trans hcx
  have h1 := (congrArg h hy').trans hcy
  obtain ⟨hfr,hft⟩ := hf.below hh hp h0 h1
  have hgs := (hg.below hh hp ((congrArg h hx'').trans hcx)
    ((congrArg h hz').trans hcz)).1
  let F := f '' Icc 0 r
  let D := g '' Icc 0 s
  have hclosed : IsClosed F := (isCompact_Icc.image_of_continuousOn hf.cont).isClosed
  have hconn : IsPreconnected D := isPreconnected_Icc.image g hg.cont
  have hxD : x ∈ D := ⟨_,left_mem_Icc.mpr hg.nonneg,hx''⟩
  have hzD : z ∈ D := ⟨_,right_mem_Icc.mpr hg.nonneg,hz'⟩
  have hzF : z ∈ F := by
    refine (hconn.induction₂ (fun p q => p ∈ F ↔ q ∈ F) ?_
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hxD hzD).mp
      ⟨_,left_mem_Icc.mpr hf.nonneg,hx'⟩
    intro p _
    by_cases hpf : p ∈ F
    · obtain ⟨t,ht,rfl⟩ := hpf
      filter_upwards [(hf.open_below hr ht hu hp h0 h1 hfr).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with q hq hq'
      obtain ⟨u,hu',rfl⟩ := hq'
      exact iff_of_true ⟨_,ht,rfl⟩ (hq (hg.maps hu') (hgs _ hu'))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds hpf)] with q hq
    exact iff_of_false hpf hq
  obtain ⟨t,ht,rfl⟩ := hzF
  rcases ht.1.eq_or_lt with h | h
  · exact Or.inl (h ▸ hx')
  rcases ht.2.eq_or_lt with k | k
  · exact Or.inr (k.symm ▸ hy')
  exact (hcz.not_lt (hft _ ⟨h,k⟩)).elim

end CQL.Ends
