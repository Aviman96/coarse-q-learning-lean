module

public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Separation.Regular

/-!
# Attaching an accumulation point to a continuous graph

For December B.1(ii), p. 62, lines 2884–2887. Near a finite fiber,
upper hemicontinuity separates its values. A continuous section on an
interval cannot pass from one separated region to another.
-/

public section

namespace CQL

open Filter Set
open scoped Topology

variable {E : Type*} [TopologicalSpace E] [T3Space E]
variable {F : ℝ → Set E} {I : Set ℝ} {f : ℝ → E} {x : ℝ} {v : E}

/-- A cluster point over a finite fiber determines the limit of the
section at that level. We need upper hemicontinuity only at that level. -/
theorem tendsto_branch_of_mem_closure (hu : UpperHemicontinuousAt F x)
    (hfin : (F x).Finite) (hc : IsPreconnected I) (hf : ContinuousOn f I)
    (hsel : ∀ t ∈ I, f t ∈ F t)
    (hp : (x,v) ∈ closure ((fun t => (t,f t)) '' I)) :
    Tendsto f (𝓝[I] x) (𝓝 v) := by
  rw [tendsto_def]
  intro V hV
  have hothers : (F x \ {v}).Finite := hfin.sdiff
  have hnot : v ∈ (F x \ {v})ᶜ := fun h => h.2 rfl
  obtain ⟨D,hD,hd,hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hV (hothers.isClosed.isOpen_compl.mem_nhds hnot))
  have hv : v ∈ interior D := mem_interior_iff_mem_nhds.mpr hD
  have hcover : F x ⊆ interior D ∪ Dᶜ := by
    intro w hw
    by_cases hwD : w ∈ D
    · have he : w = v := by
        by_contra hn
        exact (hsub hwD).2 ⟨hw,hn⟩
      exact Or.inl (he.symm ▸ hv)
    exact Or.inr hwD
  obtain ⟨a,b,hx,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hu.forall_isOpen _ (isOpen_interior.union hd.isOpen_compl) hcover)
  let J := I ∩ Ioo a b
  have hJ : IsPreconnected J := (hc.ordConnected.inter ordConnected_Ioo).isPreconnected
  have him := hJ.image f (hf.mono inter_subset_left)
  have hhit : (f '' J ∩ interior D).Nonempty := by
    obtain ⟨_,hw,t,ht,rfl⟩ := mem_closure_iff.mp hp (Ioo a b ×ˢ interior D)
      (isOpen_Ioo.prod isOpen_interior) ⟨hx,hv⟩
    exact ⟨f t,⟨t,⟨ht,hw.1⟩,rfl⟩,hw.2⟩
  have himcov : f '' J ⊆ interior D ∪ Dᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact hab ht.2 (hsel t ht.1)
  have hstay := him.subset_left_of_subset_union isOpen_interior hd.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) himcov hhit
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isOpen_Ioo.mem_nhds hx)] with t ht ht'
  exact (hsub (interior_subset (hstay ⟨t,⟨ht,ht'⟩,rfl⟩))).1

/-- Adjoining a finite endpoint reached in the closure gives a
path-connected graph. No choice of a particular approaching sequence
or of a direction of approach is needed. -/
theorem isPathConnected_insert_branch (hu : UpperHemicontinuousAt F x)
    (hfin : (F x).Finite) (hc : IsPreconnected I) (hf : ContinuousOn f I)
    (hsel : ∀ t ∈ I, f t ∈ F t) (hx : x ∉ I)
    (hp : (x,v) ∈ closure ((fun t => (t,f t)) '' I)) :
    IsPathConnected (insert (x,v) ((fun t => (t,f t)) '' I)) := by
  have hlim := tendsto_branch_of_mem_closure hu hfin hc hf hsel hp
  have hm : MapsTo Prod.fst ((fun t => (t,f t)) '' I) I := by
    rintro _ ⟨t,ht,rfl⟩
    exact ht
  have hxcl : x ∈ closure I := hm.closure continuous_fst hp
  have hc' : IsPreconnected (insert x I) :=
    hc.subset_closure (subset_insert _ _) (insert_subset hxcl subset_closure)
  let g (t : ℝ) := if t = x then v else f t
  have hg : g x = v := ite_eq_left rfl
  have heq : EqOn g f I := fun t ht => ite_eq_right (fun e : t = x => hx (e ▸ ht))
  have hg' : ContinuousOn g (insert x I) := by
    intro t ht
    rw [continuousWithinAt_insert]
    rcases mem_insert_iff.mp ht with rfl | ht'
    · change Tendsto g (𝓝[I] t) (𝓝 (g t))
      rw [hg]
      exact hlim.congr' heq.symm.eventuallyEq_nhdsWithin
    exact (hf.congr heq) t ht'
  have him : IsPathConnected ((fun t => (t,g t)) '' insert x I) :=
    (hc'.convex.isPathConnected (insert_nonempty _ _)).image' (continuousOn_id.prodMk hg')
  have hagree : EqOn (fun t => (t,g t)) (fun t => (t,f t)) I :=
    fun t ht => Prod.ext rfl (heq ht)
  rw [image_insert_eq,hagree.image_eq,hg] at him
  exact him

end CQL
