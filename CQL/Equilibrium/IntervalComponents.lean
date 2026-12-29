module

public import CQL.Equilibrium.IntervalBranches
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Clopen

/-!
# Components over an interval of regular sensitivities

December B.1(ii), p. 61, lines 2771–2773 and p. 62, lines 2908–2912.
We use the product coordinates (sensitivity, valuation) on the restricted
SVE graph. A global branch over the interval is one whole component there.
-/

public section

namespace CQL.Regularity

open Filter Set
open scoped Topology

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- At each point, the other labels disagree on a neighborhood by
continuity and finiteness. Thus the label is locally constant, and hence
constant on each connected component. -/
private theorem same_label {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {n : ℕ} {b : Fin n → ℝ → E} (ha : ∀ i, AnalyticOnNhd ℝ (b i) I)
    {G : Set (ℝ × E)} (hg : ∀ p ∈ G, p.1 ∈ I ∧ ∃! j, b j p.1 = p.2)
    {x : ℝ × E} (hx : x ∈ G) (i : Fin n) (hi : b i x.1 = x.2)
    {y : ℝ × E} (hy : y ∈ connectedComponentIn G x) : b i y.1 = y.2 := by
  let P (p : ℝ × E) := b i p.1 = p.2
  have hc : IsPreconnected (connectedComponentIn G x) := isPreconnected_connectedComponentIn
  refine (hc.induction₂ (fun p q => P p ↔ P q) ?_ (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) (mem_connectedComponentIn hx) hy).mp hi
  intro z hz
  obtain ⟨hzI,j,hj,hun⟩ := hg z (connectedComponentIn_subset _ _ hz)
  have he (k : Fin n) : ∀ᶠ u in 𝓝 z, b k u.1 = u.2 → k = j := by
    by_cases hkj : k = j
    · exact .of_forall fun _ _ => hkj
    have hcont : ContinuousAt (fun u : ℝ × E => b k u.1) z :=
      (ha k z.1 hzI).continuousAt.comp continuousAt_fst
    have hn : b k z.1 ≠ z.2 := fun e => hkj (hun k e)
    filter_upwards [(hcont.ne_iff_eventually_ne continuousAt_snd).mp hn] with _ hu
    exact fun e => (hu e).elim
  filter_upwards [(eventually_all.mpr he).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with u hu huc
  obtain ⟨_,k,hk,_⟩ := hg u (connectedComponentIn_subset _ _ huc)
  have hkj := hu k hk
  subst k
  exact ⟨fun hp => (congrArg (fun k => b k u.1) (hun i hp)).trans hk,
    fun hq => (congrArg (fun k => b k z.1) (hu i hq)).trans hj⟩

private theorem labels_real (T : ReducedTree S) {I : Set ℝ} (hpos : I ⊆ Ioi 0)
    {n : ℕ} {b : Fin n → ℝ → Valuation S}
    (he : ∀ β : Sensitivity, (β : ℝ) ∈ I → Function.Injective (fun i => b i β) ∧
      range (fun i => b i β) = sveSet T β) {t : ℝ} (ht : t ∈ I) :
    Function.Injective (fun i => b i t) ∧ range (fun i => b i t) = sveSet T t.toNNReal := by
  have hcoe := Real.coe_toNNReal t (le_of_lt (hpos ht))
  have h := he t.toNNReal (hcoe.symm ▸ ht)
  rw [hcoe] at h
  exact h

/-- Each graph in a disjoint exhaustive finite family is both a connected
component and a path component of the graph restricted to the interval. -/
theorem interval_branch_component (T : ReducedTree S) {I : Set ℝ}
    (hconn : IsPreconnected I) (hpos : I ⊆ Ioi 0)
    {n : ℕ} {b : Fin n → ℝ → Valuation S} (ha : ∀ i, AnalyticOnNhd ℝ (b i) I)
    (he : ∀ β : Sensitivity, (β : ℝ) ∈ I → Function.Injective (fun i => b i β) ∧
      range (fun i => b i β) = sveSet T β) (i : Fin n) {t : ℝ} (ht : t ∈ I) :
    let G := {z : ℝ × Valuation S | z.1 ∈ I ∧ IsSVE T z.1.toNNReal z.2}
    let A := (fun x : ℝ => (x,b i x)) '' I
    IsPathConnected A ∧ connectedComponentIn G (t,b i t) = A ∧
      pathComponentIn G (t,b i t) = A := by
  intro G A
  have hg (p : ℝ × Valuation S) (hp : p ∈ G) : p.1 ∈ I ∧ ∃! j, b j p.1 = p.2 := by
    obtain ⟨hinj,hr⟩ := labels_real T hpos he hp.1
    refine ⟨hp.1,hinj.mem_range_iff_existsUnique.mp ?_⟩
    rw [hr]
    exact hp.2
  have hA : A ⊆ G := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hx,?_⟩
    change b i x ∈ sveSet T x.toNNReal
    rw [← (labels_real T hpos he hx).2]
    exact mem_range_self i
  have hp : IsPathConnected A := (hconn.convex.isPathConnected ⟨t,ht⟩).image'
    (continuousOn_id.prodMk (ha i).continuousOn)
  have hx : (t,b i t) ∈ A := ⟨t,ht,rfl⟩
  have hc : connectedComponentIn G (t,b i t) ⊆ A := by
    intro y hy
    exact ⟨y.1,(connectedComponentIn_subset _ _ hy).1,
      Prod.ext rfl (same_label ha hg (hA hx) i rfl hy)⟩
  have hs : pathComponentIn G (t,b i t) ⊆ connectedComponentIn G (t,b i t) :=
    (isPathConnected_pathComponentIn (hA hx)).isConnected.isPreconnected.subset_connectedComponentIn
      (mem_pathComponentIn_self (hA hx)) pathComponentIn_subset
  exact ⟨hp,Subset.antisymm hc (hp.isConnected.isPreconnected.subset_connectedComponentIn hx hA),
    Subset.antisymm (hs.trans hc) (hp.subset_pathComponentIn hx hA)⟩

/-- Over a nonempty open regular interval the collections of connected
components and of path components are both finite. -/
theorem interval_components_finite (T : ReducedTree S) {I : Set ℝ}
    (hI : IsOpen I) (hne : I.Nonempty) (hconn : IsPreconnected I) (hpos : I ⊆ Ioi 0)
    (hr : ∀ β : Sensitivity, (β : ℝ) ∈ I → Regular T β) :
    let G := {z : ℝ × Valuation S | z.1 ∈ I ∧ IsSVE T z.1.toNNReal z.2}
    (connectedComponentIn G '' G).Finite ∧ (pathComponentIn G '' G).Finite := by
  intro G
  obtain ⟨n,_,b,ha,he⟩ := interval_branches T hI hne hconn hpos hr
  let A (i : Fin n) := (fun x : ℝ => (x,b i x)) '' I
  have hboth (z : ℝ × Valuation S) (hz : z ∈ G) :
      ∃ i, connectedComponentIn G z = A i ∧ pathComponentIn G z = A i := by
    rcases z with ⟨t,v⟩
    obtain ⟨ht,hv⟩ := hz
    have hv' : v ∈ range (fun i => b i t) := by
      rw [(labels_real T hpos he ht).2]
      exact hv
    obtain ⟨i,rfl⟩ := hv'
    exact ⟨i,(interval_branch_component T hconn hpos ha he i ht).2⟩
  refine ⟨(finite_range A).subset ?_,(finite_range A).subset ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,hi,_⟩ := hboth z hz
    exact ⟨i,hi.symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨i,_,hi⟩ := hboth z hz
    exact ⟨i,hi.symm⟩

end CQL.Regularity
