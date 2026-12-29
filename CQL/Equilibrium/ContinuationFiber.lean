module

public import CQL.Equilibrium.ContinuationBound
public import CQL.Equilibrium.ContinuationBranch
public import CQL.Equilibrium.RegularFibers

/-!
# Continuation of an all-regular equilibrium fiber

December B.1(i), lines 2878–2881. We allow all admissible fixed-support
parameters to vary with sensitivity. A single neighborhood works for the
entire fiber. The branch labels are the original SVE valuations.
-/

@[expose] public section
noncomputable section

namespace CQL.Regularity
open Filter Set Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}

/-- Lines 2741–2744 and 2788–2790. A single regular SVE persists in any
prescribed neighborhood under all small admissible changes of (p, π, β).
No assumption on the remaining roots is needed for this implication. -/
theorem regular_essential (x : Point H) {v : Valuation S}
    (hv : IsSVE (tree x) x.2 v) (hr : RegularAt (tree x) x.2 v)
    {U : Set (Valuation S)} (hu : U ∈ 𝓝 v) :
    ∀ᶠ y in 𝓝 x, ∃ w ∈ U, IsSVE (tree y) y.2 w ∧ RegularAt (tree y) y.2 w := by
  obtain ⟨b,hb,ha,hg⟩ := analytic_branch x hv hr
  have hc : ContinuousAt (fun y => b (coords y)) x :=
    ha.continuousAt.comp continuous_coords.continuousAt
  have ht : Tendsto (fun y => (y,b (coords y))) (𝓝 x) (𝓝 (x,v)) := by
    rw [← hb]
    exact continuousAt_id.prodMk hc
  filter_upwards [ht.eventually hg,ht.eventually (eventually_regularAt (x := x) hr),
    hc.preimage_mem_nhds (show U ∈ 𝓝 (b (coords x)) from hb.symm ▸ hu)] with y hy hr' hu'
  exact ⟨b (coords y),hu',hy.mpr rfl,hr'⟩

private theorem local_slice {V : Type*} {A B : Set V} {U : V → Set V}
    (hd : A.PairwiseDisjoint U) (f : A → V) (hr : range f = B)
    (hu : ∀ i : A, f i ∈ U i) (i : A) : U i ∩ B = {f i} := by
  rw [← hr]
  ext v
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hv,j,rfl⟩
    have e : j = i := by
      by_contra hn
      exact disjoint_left.mp (hd j.property i.property (fun e => hn (Subtype.ext e))) (hu j) hv
    rw [e]
  · rintro rfl
    exact ⟨hu i,⟨i,rfl⟩⟩

/-- Every root is continued by a locally analytic function of the ambient
coordinates. Each fixed open neighborhood contains precisely its continued
root. All nearby admissible fibers are exhausted without repetition. -/
theorem parameter_continuation (x : Point H) (hr : Regular (tree x) x.2) :
    (sveSet (tree x) x.2).Finite ∧
    ∃ (b : ↥(sveSet (tree x) x.2) → Ambient H → Valuation S)
      (U : Valuation S → Set (Valuation S)),
      (∀ i, b i (coords x) = i) ∧
      (∀ v, v ∈ U v ∧ IsOpen (U v)) ∧ (sveSet (tree x) x.2).PairwiseDisjoint U ∧
      ∀ᶠ y in 𝓝 x, (∀ i, AnalyticAt ℝ (b i) (coords y)) ∧
        (∀ i : ↥(sveSet (tree x) x.2), U i ∩ sveSet (tree y) y.2 = {b i (coords y)}) ∧
        Function.Injective (fun i => b i (coords y)) ∧
        range (fun i => b i (coords y)) = sveSet (tree y) y.2 ∧
        Regular (tree y) y.2 ∧ (sveSet (tree y) y.2).Finite ∧
        (sveSet (tree y) y.2).ncard = (sveSet (tree x) x.2).ncard := by
  have hf := finite_of_regular _ hr
  let _ : Finite ↥(sveSet (tree x) x.2) := hf
  choose b hb ha hg using fun i : ↥(sveSet (tree x) x.2) =>
    analytic_branch x i.property (hr _ i.property)
  obtain ⟨U,hu,hd⟩ := hf.t2_separation
  refine ⟨hf,b,U,hb,hu,hd,?_⟩
  have hc (i) : ContinuousAt (fun y => b i (coords y)) x :=
    (ha i).continuousAt.comp continuous_coords.continuousAt
  have hmatch := exhaust (upper x) hf (fun i y => b i (coords y)) hb hc hg
  have hreg (i) : ∀ᶠ y in 𝓝 x, RegularAt (tree y) y.2 (b i (coords y)) := by
    have ht : Tendsto (fun y => (y,b i (coords y))) (𝓝 x) (𝓝 (x,(i : Valuation S))) := by
      rw [← hb i]
      exact continuousAt_id.prodMk (hc i)
    exact ht.eventually (eventually_regularAt (x := x) (hr _ i.property))
  have han (i) : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ (b i) (coords y) :=
    (continuous_coords.tendsto x).eventually (ha i).eventually_analyticAt
  have hstay (i : ↥(sveSet (tree x) x.2)) : ∀ᶠ y in 𝓝 x, b i (coords y) ∈ U i :=
    (hc i).preimage_mem_nhds ((hu i).2.mem_nhds (by rw [hb]; exact (hu i).1))
  filter_upwards [hmatch,eventually_all.mpr hreg,eventually_all.mpr han,
    eventually_all.mpr hstay] with y hm hr' ha' hs
  refine ⟨ha',local_slice hd _ hm.2.1 hs,hm.1,hm.2.1,?_,hm.2.2⟩
  intro v hv
  obtain ⟨i,rfl⟩ := (show v ∈ range (fun i => b i (coords y)) from hm.2.1.symm ▸ hv)
  exact hr' i

/-- B.1(i) and Main Theorem 1(i). The count on a fixed tree is locally
constant at any regular level in the nonnegative sensitivity space. -/
theorem locally_constant_count (T : ReducedTree S) (β : Sensitivity) (hr : Regular T β) :
    (sveSet T β).Finite ∧
      ∀ᶠ t in 𝓝 β, Regular T t ∧ (sveSet T t).Finite ∧ (sveSet T t).ncard = (sveSet T β).ncard := by
  obtain ⟨hf,_,_,_,_,_,h⟩ := parameter_continuation (T.parameters,β) hr
  have hc : Continuous (fun t : Sensitivity => (T.parameters,t)) :=
    continuous_const.prodMk continuous_id
  exact ⟨hf,((hc.tendsto β).eventually h).mono fun _ ht => ht.2.2.2.2⟩

end CQL.Regularity
