module

public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Choose

/-!
# Analytic sections over an interval

For December B.1(ii), lines 2908–2912. Over a real interval the local
sections can be continued without ambiguity. We use that an intersection
of two intervals is connected and that each section is locally isolated.
-/

@[expose] public section

namespace CQL

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Around each point there is a *common* neighborhood on which every
element of every fiber has an analytic continuation. A fixed neighborhood
of that element isolates the section throughout the common neighborhood. -/
def HasLocalAnalyticSections (F : ℝ → Set E) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ v ∈ F y, ∃ b : ℝ → E, ∃ V ∈ 𝓝 v,
    ∀ z ∈ U, AnalyticAt ℝ b z ∧ V ∩ F z = {b z}

namespace HasLocalAnalyticSections

variable {F : ℝ → Set E} {I J K : Set ℝ} {x y z : ℝ}

/-- The analytic identity principle extends agreement near one point to
the entire overlap. The isolation property supplies that initial agreement. -/
private theorem agree (h : HasLocalAnalyticSections F I)
    (hj : IsOpen J) (hcj : IsPreconnected J) (hk : IsOpen K) (hck : IsPreconnected K)
    {f g : ℝ → E} (hf : AnalyticOnNhd ℝ f J) (hf' : ∀ t ∈ J, f t ∈ F t)
    (hg : AnalyticOnNhd ℝ g K) (hg' : ∀ t ∈ K, g t ∈ F t)
    (hx : x ∈ I) (hxj : x ∈ J) (hxk : x ∈ K) (he : f x = g x) :
    EqOn f g (J ∩ K) := by
  obtain ⟨U,hu,hU⟩ := h x hx
  obtain ⟨b,V,hv,hb⟩ := hU x (mem_of_mem_nhds hu) _ (hf' x hxj)
  have hv' : V ∈ 𝓝 (g x) := he ▸ hv
  refine (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hg.mono inter_subset_right) (hcj.ordConnected.inter hck.ordConnected).isPreconnected
    ⟨hxj,hxk⟩ ?_
  filter_upwards [hu,hj.mem_nhds hxj,hk.mem_nhds hxk,
    (hf x hxj).continuousAt.preimage_mem_nhds hv,
    (hg x hxk).continuousAt.preimage_mem_nhds hv'] with t ht htj htk hft hgt
  have hs : (V ∩ F t).Subsingleton := by rw [(hb t ht).2]; exact subsingleton_singleton
  exact hs ⟨hft,hf' t htj⟩ ⟨hgt,hg' t htk⟩

/-- Each starting value admits a section on an open interval containing
both specified points. -/
private def Reaches (F : ℝ → Set E) (I : Set ℝ) (x y : ℝ) : Prop :=
  ∀ v ∈ F x, ∃ J : Set ℝ, ∃ f : ℝ → E, J ⊆ I ∧ IsOpen J ∧ IsPreconnected J ∧
    x ∈ J ∧ y ∈ J ∧ f x = v ∧ AnalyticOnNhd ℝ f J ∧ ∀ t ∈ J, f t ∈ F t

private theorem reaches_trans (h : HasLocalAnalyticSections F I)
    (hxy : Reaches F I x y) (hyz : Reaches F I y z) : Reaches F I x z := by
  classical
  intro v hv
  obtain ⟨J,f,hji,hj,hcj,hxj,hyj,hfx,hf,hf'⟩ := hxy v hv
  obtain ⟨K,g,hki,hk,hck,hyk,hzk,hgy,hg,hg'⟩ := hyz (f y) (hf' y hyj)
  have he := h.agree hj hcj hk hck hf hf' hg hg' (hji hyj) hyj hyk hgy.symm
  have hleft := J.piecewise_eqOn f g
  have hright : EqOn (J.piecewise f g) g K := by
    rw [eqOn_piecewise]
    exact ⟨fun _ ht => he ⟨ht.2,ht.1⟩,fun _ _ => rfl⟩
  refine ⟨J ∪ K,J.piecewise f g,union_subset hji hki,hj.union hk,
    IsPreconnected.union y hyj hyk hcj hck,Or.inl hxj,Or.inr hzk,(hleft hxj).trans hfx,?_,?_⟩
  · rintro t (ht | ht)
    · exact (hf.congr hj hleft.symm) t ht
    · exact (hg.congr hk hright.symm) t ht
  · rintro t (ht | ht)
    · rw [hleft ht]
      exact hf' t ht
    · rw [hright ht]
      exact hg' t ht

/-- A common local interval works in both directions. Transitivity then
allows continuation from any starting point to any other point. -/
private theorem reaches (h : HasLocalAnalyticSections F I)
    (ho : IsOpen I) (hc : IsPreconnected I) (hx : x ∈ I) (hy : y ∈ I) :
    Reaches F I x y := by
  refine hc.induction₂' (Reaches F I) ?_ (fun _ _ _ _ _ _ => h.reaches_trans) hx hy
  intro t ht
  obtain ⟨U,hu,hU⟩ := h t ht
  obtain ⟨a,b,htab,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hu (ho.mem_nhds ht))
  have hr (s r : ℝ) (hs : s ∈ Ioo a b) (hr : r ∈ Ioo a b) : Reaches F I s r := by
    intro v hv
    obtain ⟨f,V,hvV,hf⟩ := hU s (hab hs).1 v hv
    have hvs : v ∈ V ∩ F s := ⟨mem_of_mem_nhds hvV,hv⟩
    rw [(hf s (hab hs).1).2,mem_singleton_iff] at hvs
    refine ⟨Ioo a b,f,fun _ hw => (hab hw).2,isOpen_Ioo,isPreconnected_Ioo,hs,hr,
      hvs.symm,fun w hw => (hf w (hab hw).1).1,?_⟩
    intro w hw
    have hfw : f w ∈ V ∩ F w := by rw [(hf w (hab hw).1).2]; exact mem_singleton _
    exact hfw.2
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htab)] with u hu'
  exact ⟨hr t u htab hu',hr u t hu' htab⟩

private theorem through (h : HasLocalAnalyticSections F I)
    (ho : IsOpen I) (hc : IsPreconnected I) (hx : x ∈ I) (v : E) (hv : v ∈ F x) :
    ∃ b : ℝ → E, b x = v ∧ AnalyticOnNhd ℝ b I ∧ ∀ t ∈ I, b t ∈ F t := by
  choose! J f hji hj hcj hxj hyj hfx hf hf' using
    fun y (hy : y ∈ I) => h.reaches ho hc hx hy v hv
  let b (y : ℝ) := f y y
  refine ⟨b,hfx x hx,?_,fun t ht => hf' t ht t (hyj t ht)⟩
  intro t ht
  refine (hf t ht t (hyj t ht)).congr ?_
  filter_upwards [(hj t ht).mem_nhds (hyj t ht)] with y hy
  have hyi := hji t ht hy
  exact h.agree (hj t ht) (hcj t ht) (hj y hyi) (hcj y hyi)
    (hf t ht) (hf' t ht) (hf y hyi) (hf' y hyi) hx (hxj t ht) (hxj y hyi)
    ((hfx t ht).trans (hfx y hyi).symm) ⟨hy,hyj y hyi⟩

/-- Label all fibers simultaneously by any one of them. The labels stay
distinct and cover every fiber on the whole open interval. -/
theorem branches (h : HasLocalAnalyticSections F I)
    (ho : IsOpen I) (hc : IsPreconnected I) (hx : x ∈ I) :
    ∃ b : ↥(F x) → ℝ → E, (∀ i, b i x = i) ∧ (∀ i, AnalyticOnNhd ℝ (b i) I) ∧
      ∀ y ∈ I, Function.Injective (fun i => b i y) ∧ range (fun i => b i y) = F y := by
  choose b hbx hb hb' using fun i : ↥(F x) => h.through ho hc hx i i.property
  refine ⟨b,hbx,hb,?_⟩
  intro y hy
  constructor
  · intro i j hij
    have he := h.agree ho hc ho hc (hb i) (hb' i) (hb j) (hb' j) hy hy hy hij
    exact Subtype.ext ((hbx i).symm.trans ((he ⟨hx,hx⟩).trans (hbx j)))
  · apply Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact hb' i y hy
    · intro v hv
      obtain ⟨g,hgy,hg,hg'⟩ := h.through ho hc hy v hv
      let i : ↥(F x) := ⟨g x,hg' x hx⟩
      have he := h.agree ho hc ho hc (hb i) (hb' i) hg hg' hx hx hx (hbx i)
      exact ⟨i,(he ⟨hy,hy⟩).trans hgy⟩

end HasLocalAnalyticSections
end CQL
