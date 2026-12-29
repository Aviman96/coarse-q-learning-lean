module

public import CQL.ExpandingVariation.Projector
public import CQL.ExpandingVariation.Span

/-! # The whole expanding space is excited by the pair means -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Avoidance GenericSelection Isolation

variable {I : Type*} [Fintype I] [DecidableEq I]
    {T : ReducedTree I} {β : Sensitivity} {v : Valuation I}

theorem nontrivial_expansion (hv : IsSVE T β v) (he : expanding T β v) :
    plus (derivative T β v) ≠ ⊥ := by
  obtain ⟨z,hz,hr⟩ := he
  obtain ⟨l,hl,he⟩ := sufficient_observation hv hz
  exact nonzero _ hr hl (ContinuousLinearMap.ext he)

theorem inside (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :
    plus (derivative T β v) ≤ differences T := by
  intro x hx
  obtain ⟨y,rfl⟩ := preimage _ hx
  exact quotient T β v y

theorem projected_span (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :
    Submodule.span ℝ (project (derivative T β v) '' gaps T) = ⊤ := by
  rw [← Submodule.map_span]
  refine eq_top_iff.mpr fun x _ => ?_
  exact ⟨x,inside T β v x.property,fix _ x⟩

theorem separates (f : plus (derivative T β v) →ₗ[ℝ] ℝ) (hf : f ≠ 0) (p : Pair I) :
    ∃ j : Incidence T.support, f (project (derivative T β v) (mean T j - p)) ≠ 0 := by
  by_contra! h
  have he : Submodule.span ℝ (project (derivative T β v) '' gaps T) ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,⟨i,j,rfl⟩,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,← sub_sub_sub_cancel_right (mean T i) (mean T j) p,
      map_sub,map_sub,h,h,sub_zero]
  rw [projected_span] at he
  exact hf (LinearMap.ker_eq_top.mp (eq_top_iff.mpr he))

def weights (T : ReducedTree I) (β : Sensitivity) (v : Valuation I)
    (j : Incidence T.support) : ℝ :=
  T.parameters.mass j.1 * logit β v j.1.val j.2.val

theorem weight_pos (j : Incidence T.support) : 0 < weights T β v j :=
  mul_pos (T.parameters.mass_pos _) ((logit_pos_iff ..).mpr j.2.property)

def meanVariation (T : ReducedTree I) (β : Sensitivity) (v : Valuation I)
    (f : plus (derivative T β v) →ₗ[ℝ] ℝ) : ℝ :=
  ∑ j : Incidence T.support, weights T β v j *
    (f (project (derivative T β v) (mean T j - stationary T β v)))^2

theorem definite (f : plus (derivative T β v) →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    0 < meanVariation T β v f := by
  obtain ⟨j,hj⟩ := separates f hf (stationary T β v)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _))
    ⟨j,Finset.mem_univ _,mul_pos (weight_pos j) (sq_pos_of_ne_zero hj)⟩

end CQL.ExpandingVariation
