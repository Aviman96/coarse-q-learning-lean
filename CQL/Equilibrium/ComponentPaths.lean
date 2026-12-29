module

public import CQL.Equilibrium.FiniteComponents
public import CQL.Math.BranchEndpoint
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Path connectedness of the full SVE graph's connected components

December B.1(ii), p. 61, lines 2761–2762 and p. 62, lines 2884–2887.
We prove that each path component is open in the graph by attaching
all branches accumulating at a given graph point to that point.
-/

public section

namespace CQL.Regularity

open Filter Set
open scoped Topology

/-- The relation of being joined in the ambient set propagates throughout
a connected component when it holds locally at each point. -/
private theorem path_eq_of_local {X : Type*} [TopologicalSpace X] {G : Set X}
    (h : ∀ p ∈ G, ∀ᶠ q in 𝓝 p, q ∈ G → q ∈ pathComponentIn G p)
    {x : X} (hx : x ∈ G) : pathComponentIn G x = connectedComponentIn G x := by
  refine Subset.antisymm
    ((isPathConnected_pathComponentIn hx).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self hx) pathComponentIn_subset) ?_
  intro y hy
  have hc : IsPreconnected (connectedComponentIn G x) := isPreconnected_connectedComponentIn
  refine hc.induction₂ (JoinedIn G) ?_ (fun _ _ _ _ _ _ => JoinedIn.trans)
    (fun _ _ _ _ => JoinedIn.symm) (mem_connectedComponentIn hx) hy
  intro p hp
  filter_upwards [(h p (connectedComponentIn_subset _ _ hp)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q hq hq'
  exact hq (connectedComponentIn_subset _ _ hq')

variable {S : Type*} [Fintype S] [DecidableEq S]

private def fullGraph (T : ReducedTree S) : Set (ℝ × Valuation S) :=
  {z | 0 ≤ z.1 ∧ IsSVE T z.1.toNNReal z.2}

/-- Each branch either misses a neighborhood of the point or joins to it
at the endpoint. Finiteness lets us choose the neighborhood at once. -/
private theorem paths_from_interval (T : ReducedTree S) {p : ℝ × Valuation S}
    (hp : p ∈ fullGraph T) (hfin : (sveSet T p.1.toNNReal).Finite)
    {I : Set ℝ} (ho : IsOpen I) (hc : IsPreconnected I) (hpos : I ⊆ Ioi 0)
    (hx : p.1 ∉ I) (hr : ∀ β : Sensitivity, (β : ℝ) ∈ I → Regular T β) :
    ∀ᶠ q in 𝓝 p, q ∈ fullGraph T → q.1 ∈ I → q ∈ pathComponentIn (fullGraph T) p := by
  rcases I.eq_empty_or_nonempty with hem | hn
  · rw [hem]
    exact .of_forall fun _ _ h => False.elim h
  obtain ⟨n,_,b,ha,he⟩ := interval_branches T ho hn hc hpos hr
  have hreal (t : ℝ) (ht : t ∈ I) : range (fun i => b i t) = sveSet T t.toNNReal := by
    have e := Real.coe_toNNReal t (le_of_lt (hpos ht))
    have h := (he t.toNNReal (e.symm ▸ ht)).2
    rw [e] at h
    exact h
  have hsel (i : Fin n) (t : ℝ) (ht : t ∈ I) : b i t ∈ sveSet T t.toNNReal := by
    rw [← hreal t ht]
    exact mem_range_self i
  have hu : UpperHemicontinuousAt (fun t : ℝ => sveSet T t.toNNReal) p.1 := by
    refine UpperHemicontinuousAt.of_forall_isOpen fun U hU hsub => ?_
    exact (continuous_real_toNNReal.tendsto p.1).eventually
      ((upperHemicontinuous_sveSet T).forall_isOpen p.1.toNNReal U hU hsub)
  let A (i : Fin n) := (fun t : ℝ => (t,b i t)) '' I
  have hsub (i) : A i ⊆ fullGraph T := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨le_of_lt (hpos ht),hsel i t ht⟩
  have hattach (i) : ∀ᶠ q in 𝓝 p, q ∈ A i → q ∈ pathComponentIn (fullGraph T) p := by
    by_cases h : p ∈ closure (A i)
    · have hpath : IsPathConnected (insert p (A i)) :=
        isPathConnected_insert_branch (v := p.2) hu hfin hc (ha i).continuousOn (hsel i) hx h
      exact .of_forall fun _ hq => hpath.subset_pathComponentIn
        (mem_insert p _) (insert_subset hp (hsub i)) (Or.inr hq)
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show p ∈ (closure (A i))ᶜ from h)] with _ hq
      exact fun he => (hq (subset_closure he)).elim
  filter_upwards [eventually_all.mpr hattach] with q hq
  intro hg hi
  obtain ⟨i,hi'⟩ := (show q.2 ∈ range (fun i => b i q.1) from (hreal _ hi).symm ▸ hg.2)
  exact hq i ⟨q.1,hi,Prod.ext rfl hi'⟩

/-- Avoid all other cuts, including zero, in a small time interval.
Its two sides are regular. At the center use the finite fiber directly. -/
private theorem paths_near (T : ReducedTree S) {C : Set ℝ} (hC : C.Finite)
    (hr : ∀ β : Sensitivity, (β : ℝ) ∉ C → Regular T β)
    {p : ℝ × Valuation S} (hp : p ∈ fullGraph T) (hf : (sveSet T p.1.toNNReal).Finite) :
    ∀ᶠ q in 𝓝 p, q ∈ fullGraph T → q ∈ pathComponentIn (fullGraph T) p := by
  let D := insert (0 : ℝ) C
  have hd : (D \ {p.1}).Finite := (hC.insert _).sdiff
  have hmem : p.1 ∈ (D \ {p.1})ᶜ := fun h => h.2 rfl
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hd.isClosed.isOpen_compl.mem_nhds hmem)
  have hside (K : Set ℝ) (ho : IsOpen K) (hc : IsPreconnected K) (hx : p.1 ∉ K) :
      ∀ᶠ q in 𝓝 p, q ∈ fullGraph T → q.1 ∈ Ioo a b → q.1 ∈ K →
        q ∈ pathComponentIn (fullGraph T) p := by
    let I := Ioi (0 : ℝ) ∩ Ioo a b ∩ K
    have hoI : IsOpen I := (isOpen_Ioi.inter isOpen_Ioo).inter ho
    have hcI : IsPreconnected I :=
      ((ordConnected_Ioi.inter ordConnected_Ioo).inter hc.ordConnected).isPreconnected
    have haway (t : ℝ) (ht : t ∈ Ioo a b) (hk : t ∈ K) : t ∉ D := by
      intro h
      exact hsub ht ⟨h,fun e => hx ((mem_singleton_iff.mp e) ▸ hk)⟩
    have hrI (β : Sensitivity) (hβ : (β : ℝ) ∈ I) : Regular T β :=
      hr β (fun h => haway _ hβ.1.2 hβ.2 (Or.inr h))
    filter_upwards [paths_from_interval T hp hf hoI hcI (fun _ ht => ht.1.1)
      (fun h => hx h.2) hrI] with q hq
    intro hg ht hk
    have hpos : 0 < q.1 := lt_of_le_of_ne hg.1 (fun e => haway _ ht hk (Or.inl e.symm))
    exact hq hg ⟨⟨hpos,ht⟩,hk⟩
  have hothers : (sveSet T p.1.toNNReal \ {p.2}).Finite := hf.sdiff
  have hnot : p.2 ∈ (sveSet T p.1.toNNReal \ {p.2})ᶜ := fun h => h.2 rfl
  filter_upwards [hside (Iio p.1) isOpen_Iio isPreconnected_Iio (lt_irrefl _),
    hside (Ioi p.1) isOpen_Ioi isPreconnected_Ioi (lt_irrefl _),
    (continuousAt_fst (p := p)).preimage_mem_nhds (isOpen_Ioo.mem_nhds hab),
    (continuousAt_snd (p := p)).preimage_mem_nhds
      (hothers.isClosed.isOpen_compl.mem_nhds hnot)] with q hl hr' ht hq
  intro hg
  rcases lt_trichotomy q.1 p.1 with hlt | he | hgt
  · exact hl hg ht hlt
  · have hval : q.2 ∈ sveSet T p.1.toNNReal := by rw [← he]; exact hg.2
    have heq : q.2 = p.2 := by
      by_contra hn
      exact hq ⟨hval,hn⟩
    rw [Prod.ext he heq]
    exact mem_pathComponentIn_self hp
  · exact hr' hg ht hgt

/-- Every connected component of the whole graph is a path component,
including at the exceptional levels and at sensitivity zero. -/
theorem sve_pathComponentIn_eq (T : ReducedTree S) {C : Set ℝ}
    (hC : C.Finite) (hpos : C ⊆ Ioi 0)
    (hreg : ∀ β : Sensitivity, (β : ℝ) ∉ C → Regular T β)
    (hf : ∀ β : Sensitivity, (β : ℝ) ∈ C → (sveSet T β).Finite) :
    let G := {z : ℝ × Valuation S | 0 ≤ z.1 ∧ IsSVE T z.1.toNNReal z.2}
    ∀ z ∈ G, pathComponentIn G z = connectedComponentIn G z := by
  intro G z hz
  refine path_eq_of_local (G := fullGraph T) ?_ hz
  intro p hp
  apply paths_near T hC hreg hp
  by_cases h : p.1 ∈ C
  · exact hf _ (by rw [Real.coe_toNNReal _ (le_of_lt (hpos h))]; exact h)
  exact finite_of_regular T (hreg _ (by rw [Real.coe_toNNReal _ hp.1]; exact h))

end CQL.Regularity
