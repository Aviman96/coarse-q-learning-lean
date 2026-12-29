module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith

/-!
# Compact injective arcs in a locally parametrized space

For the December B.1 tail count, an arc joining two points can be
constructed by local parametrizations. To concatenate two compact
arcs, cross to the second at its last encounter with the first.
-/

@[expose] public section
noncomputable section
namespace CQL.Ends
open Set Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X] {G : Set X}
    {x y z : X} {f : ℝ → X} {r : ℝ}

/-- The domain may collapse to one point if the endpoints agree. -/
structure ArcIn (G : Set X) (f : ℝ → X) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  cont : ContinuousOn f (Icc 0 r)
  inj : InjOn f (Icc 0 r)
  maps : MapsTo f (Icc 0 r) G

def Linked (G : Set X) (x y : X) : Prop :=
  ∃ (f : ℝ → X) (r : ℝ), ArcIn G f r ∧ f 0 = x ∧ f r = y

theorem Linked.symm (h : Linked G x y) : Linked G y x := by
  obtain ⟨f,r,hf,rfl,rfl⟩ := h
  let g (t : ℝ) := r - t
  have hm : MapsTo g (Icc 0 r) (Icc 0 r) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨f ∘ g,r,⟨hf.nonneg,hf.cont.comp (continuous_const.sub continuous_id).continuousOn hm,
    ?_,hf.maps.comp hm⟩,by simp [g],by simp [g]⟩
  exact fun _ ht _ hu he => sub_right_inj.mp (hf.inj (hm ht) (hm hu) he)

theorem Linked.of_parameter {t : ℝ} (hc : ContinuousOn f (uIcc 0 t))
    (hi : InjOn f (uIcc 0 t)) (hm : MapsTo f (uIcc 0 t) G) :
    Linked G (f 0) (f t) := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hc hi hm
    exact ⟨f,t,⟨ht,hc,hi,hm⟩,rfl,rfl⟩
  rw [uIcc_of_ge ht] at hc hi hm
  have hg : MapsTo (fun u : ℝ => -u) (Icc 0 (-t)) (Icc t 0) :=
    fun _ hu => ⟨le_neg.mpr hu.2,neg_nonpos.mpr hu.1⟩
  refine ⟨f ∘ (fun u => -u),-t,⟨neg_nonneg.mpr ht,hc.comp continuous_id.neg.continuousOn hg,
    ?_,hm.comp hg⟩,by simp,by simp⟩
  exact fun _ ha _ hb he => neg_injective (hi (hg ha) (hg hb) he)

variable [T2Space X]

theorem Linked.trans (h : Linked G x y) (k : Linked G y z) : Linked G x z := by
  obtain ⟨f,r,hf,hx,hy⟩ := h
  obtain ⟨g,s,hg,hy',hz⟩ := k
  let D := g ⁻¹' (f '' Icc 0 r) ∩ Icc 0 s
  have hc : IsCompact D := by
    obtain ⟨U,hu,he⟩ := continuousOn_iff_isClosed.mp hg.cont _
      (isCompact_Icc.image_of_continuousOn hf.cont).isClosed
    rw [show D = U ∩ Icc 0 s from he,inter_comm]
    exact isCompact_Icc.inter_right hu
  have hn : D.Nonempty := ⟨0,⟨r,right_mem_Icc.mpr hf.nonneg,hy.trans hy'.symm⟩,
    left_mem_Icc.mpr hg.nonneg⟩
  obtain ⟨b,⟨⟨a,ha,hab⟩,hb⟩,hmax⟩ := hc.exists_isMaxOn hn continuousOn_id
  let L := a + (s - b)
  let u (t : ℝ) := b + (t - a)
  let p (t : ℝ) := if t ≤ a then f t else g (u t)
  have hal : a ≤ L := le_add_of_nonneg_right (sub_nonneg.mpr hb.2)
  have hleft : Icc 0 a ⊆ Icc 0 r := Icc_subset_Icc_right ha.2
  have hright : MapsTo u (Icc a L) (Icc 0 s) := by
    intro t ht
    have hl := ht.1
    have hr : t ≤ a + (s - b) := ht.2
    exact ⟨hb.1.trans (le_add_of_nonneg_right (sub_nonneg.mpr hl)),
      by unfold u; linarith⟩
  have pl : EqOn p f (Icc 0 a) := fun _ ht => ite_eq_left ht.2
  have pr : EqOn p (g ∘ u) (Icc a L) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | he
    · subst t
      simp [p,u,hab]
    exact ite_eq_right he.not_ge
  have left (t : ℝ) (ht : t ∈ Icc 0 L) (ht' : t ≤ a) : t ∈ Icc 0 r :=
    hleft ⟨ht.1,ht'⟩
  have right (t : ℝ) (ht : t ∈ Icc 0 L) (ht' : ¬ t ≤ a) : u t ∈ Icc 0 s :=
    hright ⟨(lt_of_not_ge ht').le,ht.2⟩
  have disjoint (t : ℝ) (ht : t ∈ Icc 0 L) (ht' : ¬ t ≤ a) :
      g (u t) ∉ f '' Icc 0 r := by
    intro he
    have hle : u t ≤ b := hmax ⟨he,right t ht ht'⟩
    exact (lt_add_of_pos_right b (sub_pos.mpr (lt_of_not_ge ht'))).not_ge hle
  refine ⟨p,L,⟨ha.1.trans hal,?_,?_,?_⟩,
    (pl (left_mem_Icc.mpr ha.1)).trans hx,(pr (right_mem_Icc.mpr hal)).trans ?_⟩
  · rw [← Icc_union_Icc_eq_Icc ha.1 hal]
    have hu : Continuous u := continuous_const.add (continuous_id.sub continuous_const)
    exact ((hf.cont.mono hleft).congr pl).union_of_isClosed
      ((hg.cont.comp hu.continuousOn hright).congr pr) isClosed_Icc isClosed_Icc
  · intro t ht v hv he
    unfold p at he
    split_ifs at he with ha' hb' hb'
    · exact hf.inj (left t ht ha') (left v hv hb') he
    · exact (disjoint v hv hb' ⟨t,left t ht ha',he⟩).elim
    · exact (disjoint t ht ha' ⟨v,left v hv hb',he.symm⟩).elim
    have he' := hg.inj (right t ht ha') (right v hv hb') he
    unfold u at he'
    linarith
  · intro t ht
    unfold p
    split_ifs with ha'
    · exact hf.maps (left t ht ha')
    exact hg.maps (right t ht ha')
  · change g (u L) = z
    rwa [show u L = s by unfold u L; linarith]

theorem linked_of_local {A : Set X} (hc : IsPreconnected A) (ha : A ⊆ G)
    (hl : ∀ p ∈ G, ∀ᶠ q in 𝓝 p, q ∈ G → Linked G p q)
    (hx : x ∈ A) (hy : y ∈ A) : Linked G x y := by
  refine hc.induction₂ (Linked G) ?_ (fun _ _ _ _ _ _ => Linked.trans)
    (fun _ _ _ _ => Linked.symm) hx hy
  intro p hp
  filter_upwards [(hl p (ha hp)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q hq hq'
  exact hq (ha hq')

end CQL.Ends
