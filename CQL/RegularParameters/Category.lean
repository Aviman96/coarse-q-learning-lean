module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Rat.Encodable

/-!
# Interior of dense projections

For a countable union of closed sets in a product we combine two applications
of Baire's theorem. The base projections of restrictions to open intervals
control density in the vertical fibers. A countable collection of closed sets
of base points then upgrades interior in the fibers to interior in the product.
-/

@[expose] public section
noncomputable section
namespace CQL.RegularParameters

open Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every nonempty open set in which the test is dense meets its interior. -/
def LocalInterior (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → U ⊆ closure A → (U ∩ interior A).Nonempty

theorem localInterior_of_closed {A : Set X} (h : IsClosed A) : LocalInterior A := by
  rintro U ho ⟨x,hx⟩ hU
  rw [h.closure_eq] at hU
  exact ⟨x,hx,interior_maximal hU ho hx⟩

theorem LocalInterior.eventually {A : Set X} (h : LocalInterior A) :
    ∀ᶠ x in residual X, x ∈ closure A → x ∈ interior A := by
  have hd : Dense ((closure A)ᶜ ∪ interior A) := by
    refine dense_iff_inter_open.mpr fun U ho hn => ?_
    by_cases hu : U ⊆ closure A
    · exact (h U ho hn hu).mono (inter_subset_inter_right _ subset_union_right)
    obtain ⟨x,hx,hx'⟩ := not_subset.mp hu
    exact ⟨x,hx,Or.inl hx'⟩
  filter_upwards [residual_of_dense_open (isClosed_closure.isOpen_compl.union isOpen_interior) hd]
    with x hx hx'
  exact hx.resolve_left (fun hn => hn hx')

theorem LocalInterior.of_image {A : Set X} (e : X ≃ₜ Y)
    (h : LocalInterior (e '' A)) : LocalInterior A := by
  intro U ho hn hu
  have hh : e '' U ⊆ closure (e '' A) := by
    rw [← e.image_closure]
    exact image_mono hu
  have he := h _ (e.isOpenMap _ ho) (hn.image e) hh
  rw [← e.image_interior,← image_inter e.injective] at he
  exact he.of_image

theorem LocalInterior.nowhere_dense {A : Set X} (h : LocalInterior A)
    (he : interior A = ∅) : IsNowhereDense A := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hn := h (interior (closure A)) isOpen_interior ⟨x,hx⟩ interior_subset
  simp [he] at hn

private theorem rational_interval {U : Set ℝ} (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ a b : ℚ, (a : ℝ) < b ∧ Ioo (a : ℝ) (b : ℝ) ⊆ U := by
  obtain ⟨l,r,hlr,hs⟩ := hu.exists_Ioo_subset hn
  obtain ⟨a,hla,har⟩ := exists_rat_btwn hlr
  obtain ⟨b,hab,hbr⟩ := exists_rat_btwn har
  exact ⟨a,b,hab,(Ioo_subset_Ioo hla.le hbr.le).trans hs⟩

def strip (A : Set (ℝ × X)) (a b : ℝ) : Set X :=
  {x | ∃ t ∈ Ioo a b, (t,x) ∈ A}

def fiber (A : Set (ℝ × X)) (x : X) : Set ℝ :=
  {t | (t,x) ∈ A}

private def containsInterval (K : Set (ℝ × X)) (a b : ℝ) : Set X :=
  ⋂ t ∈ Ioo a b, (fun x => (t,x)) ⁻¹' K

private theorem contains_closed {K : Set (ℝ × X)} (hK : IsClosed K) (a b : ℝ) :
    IsClosed (containsInterval K a b) :=
  isClosed_biInter fun _ _ => hK.preimage (continuous_const.prodMk continuous_id)

private theorem fiber_dense {A : Set (ℝ × X)} {U : Set ℝ} {V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (hs : U ×ˢ V ⊆ closure A) {x : X} (hx : x ∈ V)
    (hp : ∀ a b : ℚ, x ∈ closure (strip A a b) → x ∈ interior (strip A a b)) :
    U ⊆ closure (fiber A x) := by
  intro t ht
  refine mem_closure_iff.mpr fun W hw htw => ?_
  obtain ⟨a,b,hab,hs'⟩ := rational_interval (hw.inter hu) ⟨t,htw,ht⟩
  have hc : x ∈ closure (strip A a b) := by
    refine mem_closure_iff.mpr fun B hb hxb => ?_
    obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hab
    obtain ⟨⟨w,y⟩,⟨hw',hy⟩,hy'⟩ :=
      mem_closure_iff.mp (hs (show (z,x) ∈ U ×ˢ V from ⟨(hs' hz).2,hx⟩)) _ (isOpen_Ioo.prod (hb.inter hv))
        ⟨hz,hxb,hx⟩
    exact ⟨y,hy.1,w,hw',hy'⟩
  obtain ⟨w,hw',hw''⟩ := interior_subset (hp a b hc)
  exact ⟨w,(hs' hw').1,hw''⟩

private theorem closed_section {A : Set (ℝ × X)} {x : X} {U : Set ℝ} (hu : IsOpen U)
    (hn : (U ∩ interior (fiber A x)).Nonempty)
    {K : ℕ → Set (ℝ × X)} (hk : ∀ i, IsClosed (K i)) (he : ⋃ i, K i = A) :
    ∃ (i : ℕ) (a b : ℚ), (a : ℝ) < b ∧ Ioo (a : ℝ) b ⊆ U ∩ fiber (K i) x := by
  have hc (i : ℕ) : IsClosed (fiber (K i) x) :=
    (hk i).preimage (continuous_id.prodMk continuous_const)
  have hr : ∀ᶠ t : ℝ in residual ℝ, ∀ i, t ∈ closure (fiber (K i) x) →
      t ∈ interior (fiber (K i) x) :=
    eventually_countable_forall.mpr fun i => (localInterior_of_closed (hc i)).eventually
  obtain ⟨t,ht,htU,htA⟩ :=
    (dense_of_mem_residual hr).exists_mem_open (hu.inter isOpen_interior) hn
  have hm : (t,x) ∈ A := (show t ∈ fiber A x from interior_subset htA)
  rw [← he] at hm
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  obtain ⟨a,b,hab,hs⟩ :=
    rational_interval (hu.inter isOpen_interior) ⟨t,htU,ht i (subset_closure hi)⟩
  exact ⟨i,a,b,hab,hs.trans (inter_subset_inter_right _ interior_subset)⟩

theorem localInterior_product [T2Space X] [BaireSpace X] {A : Set (ℝ × X)}
    (hk : IsSigmaCompact A)
    (hp : ∀ a b, LocalInterior (strip A a b)) (hf : ∀ x, LocalInterior (fiber A x)) :
    LocalInterior A := by
  obtain ⟨K,hK,he⟩ := hk
  have hc (i) := (hK i).isClosed
  have hr : ∀ᶠ x in residual X, ∀ a b : ℚ,
      x ∈ closure (strip A a b) → x ∈ interior (strip A a b) :=
    eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun b =>
      (hp a b).eventually
  have hr' : ∀ᶠ x in residual X, ∀ (i : ℕ) (a b : ℚ),
      x ∈ closure (containsInterval (K i) a b) → x ∈ interior (containsInterval (K i) a b) :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun a =>
      eventually_countable_forall.mpr fun b =>
        (localInterior_of_closed (contains_closed (hc i) a b)).eventually
  rintro B ho ⟨⟨t,y⟩,hy⟩ hb
  obtain ⟨U,V,hu,hv,ht,hy',hs⟩ := isOpen_prod_iff.mp ho t y hy
  obtain ⟨x,⟨hx,hx'⟩,hxv⟩ := (dense_of_mem_residual (hr.and hr')).exists_mem_open hv ⟨y,hy'⟩
  have hn := hf x U hu ⟨t,ht⟩ (fiber_dense hu hv (hs.trans hb) hxv hx)
  obtain ⟨i,a,b,hab,hi⟩ := closed_section hu hn hc he
  have hm : x ∈ containsInterval (K i) a b :=
    mem_iInter₂.mpr fun _ h => (hi h).2
  obtain ⟨z,hz⟩ := nonempty_Ioo.mpr hab
  refine ⟨(z,x),hs ⟨(hi hz).1,hxv⟩,interior_maximal ?_ (isOpen_Ioo.prod isOpen_interior)
    ⟨hz,hx' i a b (subset_closure hm)⟩⟩
  rintro ⟨w,u⟩ ⟨hw,hu'⟩
  rw [← he]
  exact mem_iUnion.mpr ⟨i,mem_iInter₂.mp (interior_subset hu') w hw⟩

end CQL.RegularParameters
