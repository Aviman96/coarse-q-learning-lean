module

public import CQL.ThreeArguments.Homotopy

/-! # The degrees at the two ends of the straight-line deformation -/

@[expose] public section
noncomputable section
namespace CQL.ThreeArguments

open Set Filter
open scoped Topology ContDiff

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v c : Valuation S} {t : ℝ}

open FoldIndex Degree Regularity CQL.Orientation

theorem end_degrees (β : Sensitivity) (hc : c ∈ payoffBox T) :
    DegreeOne (outerBox T) (fun v => v - c) ∧
    DegreeOne (outerBox T) (residual T β) := by
  rw [← (endpoints T β c).1, ← (endpoints T β c).2]
  exact ⟨degree_on_path β hc (left_mem_Icc.mpr zero_le_one),
    degree_on_path β hc (right_mem_Icc.mpr zero_le_one)⟩

theorem regular_tally (h : Regular T β) : tally (residual T β) (outerBox T) = 1 := by
  have hh : Good (residual T β) :=
    ⟨residual_smooth T β,residual_bound T β,nonsingular_residual T β h⟩
  have hd := (end_degrees β (assessment_mem_payoffBox T β 0)).2.2 0
    (by simp : ‖(0:Valuation S)‖ < 1)
  have he : shifted (residual T β) 0 = residual T β := by funext x; simp [shifted]
  rw [he] at hd
  exact hd hh

theorem regular_mark {x : Valuation S} (hv : IsSVE T β x) (h : RegularAt T β x) :
    marker (residual T β) (outerBox T) x = equilibriumIndex T β x ∧
      equilibriumIndex T β x = if 0 < orientationDet T β x then 1 else -1 := by
  refine ⟨?_,regular_rule T β hv h⟩
  have hm : x ∈ payoffBox T := (show x = assessment T β x from hv).symm ▸
    assessment_mem_payoffBox T β x
  have he : x ∈ zeros (residual T β) := sub_eq_zero.mpr hv
  rw [marker,ite_eq_left ⟨he,payoff_subset T hm⟩,regular_rule T β hv h,orientation,residual_jac]

theorem sum_on_box [Fintype ↥(sveSet T β)] (h : Regular T β) :
    ∑ v : ↥(sveSet T β), equilibriumIndex T β v = 1 := by
  let s := (finite_of_regular T h).toFinset
  have hs : ∀ x, x ∈ s ↔ x ∈ sveSet T β := fun _ => (finite_of_regular T h).mem_toFinset
  have he : tally (residual T β) (outerBox T) =
      ∑ v ∈ s, marker (residual T β) (outerBox T) v := by
    refine finsum_eq_sum_of_support_subset _ fun x hx => (hs x).mpr ?_
    by_contra hn
    exact hx (by simp [marker,zeros_residual,hn])
  rw [← regular_tally h, he, Finset.sum_subtype (p := fun v => v ∈ sveSet T β) s hs]
  exact Finset.sum_congr rfl fun v _ => (regular_mark v.property (h v v.property)).1.symm

end CQL.ThreeArguments
