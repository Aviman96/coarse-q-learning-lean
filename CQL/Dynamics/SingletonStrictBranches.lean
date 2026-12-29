module

public import CQL.Equilibrium.SingletonFrozen
public import CQL.Dynamics.CoveredSingleton

/-! Simultaneous local refinement in Appendix D.11 and main Theorem 6.
The threshold is uniform over all strict VE of the fixed shifted tree. -/
@[expose] public section
noncomputable section

open Filter Set
open scoped Topology
namespace CQL.HighSingleton
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def AllStrictBranches : Prop :=
  let E := {v : Valuation S // IsStrictVE T v}
  ∃ (B : Sensitivity) (V : E → Set (Valuation S)) (path : E → Sensitivity → Valuation S),
    (∀ e : E, IsOpen (V e) ∧ e.val ∈ V e ∧ Tendsto (path e) atTop (𝓝 e.val)) ∧
    Pairwise (fun i j => Disjoint (V i) (V j)) ∧ ∀ β ≥ B, ∀ e : E,
      path e β ∈ V e ∧ IsSVE T β (path e β) ∧ (∀ w ∈ V e, IsSVE T β w → w = path e β) ∧
      LocallyExponentiallyStable univ (IsNormalizedTrajectoryOn T β) (path e β) ∧
      LocallyExponentiallyStable (jointStateDomain S) (IsJointTrajectoryOn T β) (path e β,propensity T β (path e β))

/-- The D.11.p3–p4 statement even holds at each fixed singleton-supported tree,
including a shift with additional strict VE beyond those constructed by priority. -/
theorem all_strict_branches (single : ∀ s : S, {s} ∈ T.support.menus) : AllStrictBranches T := by
  classical
  let E := {v : Valuation S // IsStrictVE T v}
  have finite := strict_valuations_finite T single
  let _ : Finite E := finite
  have strictMenu (e : E) : MenuWiseStrict T.support e.val := by
    obtain ⟨a,hs,_,_⟩ := e.property
    exact (menuWiseStrict_iff_exists_strictSelector _ _).2 ⟨a,hs⟩
  have ordinary (e : E) : e.val ∈ veSet T := ((isStrictVE_iff T e.val).1 e.property).1
  have per (e : E) := covered_strict_branch T single (strictMenu e) (ordinary e)
  choose U b path hU hl hall using per
  obtain ⟨O,hO,sep⟩ := finite.t2_separation
  let V := fun e : E => interior (U e) ∩ O e.val
  have openV (e : E) : IsOpen (V e) := isOpen_interior.inter (hO e.val).2
  have memV (e : E) : e.val ∈ V e := ⟨mem_interior_iff_mem_nhds.2 (hU e),(hO e.val).1⟩
  have disj : Pairwise (fun i j : E => Disjoint (V i) (V j)) := by
    intro i j hne
    exact (sep i.property j.property (fun he => hne (Subtype.ext he))).mono inter_subset_right inter_subset_right
  have event (e : E) : ∀ᶠ β in atTop, b e ≤ β ∧ path e β ∈ V e :=
    (eventually_ge_atTop (b e)).and ((hl e).eventually ((openV e).mem_nhds (memV e)))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (eventually_all.mpr event)
  refine ⟨B,V,path,fun e => ⟨openV e,memV e,hl e⟩,disj,fun β hβ e => ?_⟩
  obtain ⟨hb,member⟩ := hB β hβ e
  obtain ⟨_,eq,unique,stable⟩ := hall e β hb
  exact ⟨member,eq,fun w hw => unique w (interior_subset hw.1),stable⟩

end CQL.HighSingleton
