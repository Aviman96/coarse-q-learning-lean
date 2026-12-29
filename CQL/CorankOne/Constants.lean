module

public import CQL.CorankOne.Criterion
public import CQL.Equilibrium.Derivatives
import Mathlib.Tactic.Ring

/-! # The constant direction and residual derivative -/

@[expose] public section
noncomputable section
namespace CQL.CorankOne
open Set Filter Function Module
open scoped ContDiff Topology

variable {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

theorem residual_apply (b : Valuation S) :
    fderiv ℝ (Regularity.residual T β) v b = b - fderiv ℝ (assessment T β) v b := by
  change fderiv ℝ (id - assessment T β) v b = _
  rw [fderiv_sub differentiableAt_id ((contDiff_assessment T β).differentiable (by simp) v),
    fderiv_id]
  rfl

theorem transverse_assessment {b : Valuation S}
    (hb : b ∉ LinearMap.range (fderiv ℝ (Regularity.residual T β) v).toLinearMap) :
    fderiv ℝ (assessment T β) v b ∉
      LinearMap.range (fderiv ℝ (Regularity.residual T β) v).toLinearMap := by
  rintro ⟨x,hx⟩
  apply hb
  refine ⟨b + x,?_⟩
  change fderiv ℝ (Regularity.residual T β) v x = _ at hx
  change fderiv ℝ (Regularity.residual T β) v (b+x) = b
  rw [map_add,hx,residual_apply,sub_add_cancel]

theorem constant_direction :
    fderiv ℝ (assessment T β) v (fun _ => 1) = 0 ∧
    fderiv ℝ (Regularity.residual T β) v (fun _ => 1) = (fun _ => 1) := by
  have he := fderiv_assessment_one T β v
  exact ⟨he,by rw [residual_apply,show fderiv ℝ (assessment T β) v (fun _ => 1) = 0 from he,
    sub_zero]⟩

end CQL.CorankOne
