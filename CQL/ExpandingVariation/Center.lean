module

public import CQL.ExpandingVariation.Expansion

/-! # Exact incidence sums and centering -/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Avoidance

variable {I : Type*} [Fintype I] [DecidableEq I]
    {T : ReducedTree I} {β : Sensitivity} {v : Valuation I}

theorem incidences {M : Type*} [AddCommMonoid M] (H : MenuSupport I)
    (f : Menu H → I → M) :
    (∑ j : Incidence H, f j.1 j.2.val) =
      ∑ i, ∑ m ∈ menusFor H i, f m i := by
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ m : Menu H, ∑ i ∈ m.val, f m i := by
      exact Finset.sum_congr rfl fun m _ =>
        (Finset.sum_subtype m.val (p := fun i => i ∈ m.val) (fun _ => Iff.rfl) (f m)).symm
    _ = ∑ m : Menu H, ∑ i, if i ∈ m.val then f m i else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter ..).symm

theorem unit_mass (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :
    (∑ j, weights T β v j) = 1 := by
  rw [show (∑ j, weights T β v j) = ∑ i, propensity T β v i from
    incidences T.support (fun m i => T.parameters.mass m * logit β v m.val i)]
  exact sum_propensity ..

theorem weighted (T : ReducedTree I) (β : Sensitivity) (v : Valuation I) :
    (∑ j, weights T β v j • mean T j) = prediction T β v := by
  rw [prediction_eq]
  exact incidences T.support (fun m i =>
    (T.parameters.mass m * logit β v m.val i) • outcome i (payoff0 T m.val i))

theorem centered (hv : IsSVE T β v) (L : Pair I →ₗ[ℝ] ℝ) :
    (∑ j, weights T β v j * L (mean T j - stationary T β v)) = 0 := by
  have he : (∑ j, weights T β v j • (mean T j - stationary T β v)) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,weighted,← Finset.sum_smul,
      unit_mass,one_smul,equilibrium_prediction hv,sub_self]
  have h := congrArg L he
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using h

end CQL.ExpandingVariation
