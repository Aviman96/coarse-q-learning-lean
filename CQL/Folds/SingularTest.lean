module

public import CQL.Folds.ResidualAction
public import CQL.Folds.Cramer
public import CQL.Equilibrium.EquilibriumIndex
public import CQL.Equilibrium.RegularFibers
public import CQL.Equilibrium.ContinuationBranch

/-!
# The state determinant is the signed equilibrium determinant

At a genuine sensitivity the real extension restricts to the model's
residual. Its determinant uses the orientation I minus Dg. The only
zero-sensitivity equilibrium is regular.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Regularity Set
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

theorem determinant_eq :
    stateDet (equation T) (v,(β:ℝ)) = orientationDet T β v := by
  have he : (fun y => equation T (y,(β:ℝ))) = Regularity.residual T β := by
    funext y
    rw [equation,evaluate_at]
    rfl
  have hh := (analytic_equation T (v,(β:ℝ))).differentiableAt.hasFDerivAt.comp (f := fun y : Valuation S => (y,(β:ℝ))) v
    (hasFDerivAt_prodMk_left v (β:ℝ))
  simp only [Function.comp_def,he] at hh
  rw [← residual_jac]
  change _ = LinearMap.det (fderiv ℝ (Regularity.residual T β) v).toLinearMap
  rw [hh.fderiv]
  rfl

theorem state_regular :
    stateDet (equation T) (v,(β:ℝ)) ≠ 0 ↔ RegularAt T β v := by
  rw [determinant_eq,orientationDet,RegularAt]
  simp only [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot]
  have hk : LinearMap.ker (1 - (fderiv ℝ (assessment T β) v).toLinearMap) =
      LinearMap.ker (normalizedJacobian T β v) := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change z - fderiv ℝ (assessment T β) v z = 0 ↔ fderiv ℝ (assessment T β) v z - z = 0
    rw [sub_eq_zero,sub_eq_zero,eq_comm]
  rw [hk]

variable {T β v}

theorem singular_pos (hv : IsSVE T β v) (hs : ¬ RegularAt T β v) : 0 < (β : ℝ) := by
  change (0 : Sensitivity) < β
  refine lt_of_le_of_ne (show (0:Sensitivity) ≤ β from β.property) ?_
  rintro rfl
  exact hs (regular_zero T v hv)

theorem singular_chart (hg : Good (equation T)) (hv : IsSVE T β v)
    (hs : ¬ RegularAt T β v) :
    ∃ g x, IsCramerChart (equation T) (v,(β:ℝ)) g x := by
  have hd := not_ne_iff.mp (mt (state_regular T β v).mp hs)
  have he := (equation_iff T β v).mpr hv
  exact exists_cramer_chart (analytic_equation T _) he hd
    (foldJacobian_ne_zero_iff.mp (hg _ he hd))

end CQL.Folds
