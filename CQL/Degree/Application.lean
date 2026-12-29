module

public import CQL.Degree.Principal
public import CQL.Equilibrium.RegularFibers

/-!
# The component formula and a jointly essential equilibrium at every level

The zero-sensitivity graph point fixes the normalization without a
regularity assumption on any of the other points in the component.
-/

@[expose] public section
noncomputable section
namespace CQL.Degree
open Set Filter Direct CQL.Orientation Regularity Regularity.Continuation
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

theorem index_zero : equilibriumIndex T 0 (assessment T 0 0) = 1 := by
  have hr := regular_zero T
  have hg : Good (Regularity.residual T 0) :=
    ⟨residual_smooth _ _,residual_bound _ _,nonsingular_residual _ _ hr⟩
  have ht := (regular_trace T (fun _ => univ) hr).trans hg.total
  have he : (finite_all_fibers T 0).toFinset = {assessment T 0 0} := by
    ext x
    simp [sveSet_zero]
  simpa only [indexSum,he,Finset.sum_singleton,mem_univ,ite_true] using ht

theorem origin_mem : (0,assessment T 0 0) ∈ equilibriumGraph T := by
  have hv := graph_point T ((isSVE_zero_iff T (assessment T 0 0)).mpr rfl)
  simpa using hv

theorem principal_component :
    principal T ∈ connectedComponentIn (equilibriumGraph T) '' equilibriumGraph T :=
  ⟨_,origin_mem T,rfl⟩

theorem component_degree {U : Set (ℝ × Valuation S)}
    (hU : U ∈ connectedComponentIn (equilibriumGraph T) '' equilibriumGraph T)
    (β : Sensitivity) :
    indexSum T (slices U) β = if U = principal T then 1 else 0 := by
  have hm : (0,assessment T 0 0) ∈ U ↔ U = principal T := by
    constructor
    · obtain ⟨x,_,rfl⟩ := hU
      exact connectedComponentIn_eq
    · rintro rfl
      exact mem_connectedComponentIn (origin_mem T)
  have he : (finite_all_fibers T 0).toFinset = {assessment T 0 0} := by
    ext x
    simp [sveSet_zero]
  rw [(component_label T hU).invariant β 0,indexSum,he,Finset.sum_singleton,index_zero]
  simp [slices,hm]

theorem principal_nonzero (β : Sensitivity) :
    ∃ p, IsSVE T β p ∧ ((β : ℝ),p) ∈ principal T ∧ equilibriumIndex T β p ≠ 0 := by
  have hs := component_degree T (principal_component T) β
  rw [ite_eq_left rfl,indexSum] at hs
  by_contra! h
  have he : (1 : ℤ) = 0 := by
    rw [← hs]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hw : p ∈ slices (principal T) β
    · exact (ite_eq_left hw).trans (h p ((finite_all_fibers T β).mem_toFinset.mp hp) hw)
    exact ite_eq_right hw
  exact one_ne_zero he

theorem principal_essential (β : Sensitivity) :
    ∃ p, IsSVE T β p ∧ ((β : ℝ),p) ∈ principal T ∧ equilibriumIndex T β p ≠ 0 ∧
      ∀ U ∈ 𝓝 p, ∀ᶠ y : Parameters T.support × Sensitivity in 𝓝 (T.parameters,β),
        ∃ w ∈ U, IsSVE (tree y) y.2 w := by
  obtain ⟨p,hp,hm,hn⟩ := principal_nonzero T β
  exact ⟨p,hp,hm,hn,fun _ hu => essential (H := T.support) (T.parameters,β) hn hu⟩

end CQL.Degree
