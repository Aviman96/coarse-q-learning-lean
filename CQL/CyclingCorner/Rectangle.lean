module

public import CQL.CyclingCorner.Norm
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A parameter-independent rectangle for each fixed negative shift -/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust

open Set Filter
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {p q : ℝ × ℝ} {V : Valuation Classes} {u η r : ℝ}
namespace Figure

open Metric
open scoped NNReal

structure Rectangle (θ : Θ) (r δ M : ℝ) : Prop where
  radius : 0 < r
  small : r < 1/4
  gap : 0 < δ
  bound : 0 < M
  uniform : ∀ p ∈ closedBall (0:ℝ × ℝ) r, Dominated δ (θ.values p) ∧
    DifferentiableAt ℝ θ.values p ∧ ‖fderiv ℝ θ.values p‖ ≤ M

theorem rectangle (hη : 0 < η) :
    ∃ r δ M, Rectangle (table (-η)) r δ M := by
  obtain ⟨δ,hδ,hd⟩ := gap_at_zero hη
  let θ := table (-η)
  have ha := analytic_values θ
  have hc : ContDiffAt ℝ 1 θ.values 0 := ha.contDiffAt
  have hn := (hc.continuousAt_fderiv (by simp)).norm
  let M := ‖fderiv ℝ θ.values 0‖ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hlt : ‖fderiv ℝ θ.values 0‖ < M := lt_add_one _
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (hd.and (ha.eventually_analyticAt.and (hn.eventually (gt_mem_nhds hlt))))
  refine ⟨min r (1/8),δ,M,lt_min hr (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),hδ,hM,?_⟩
  intro p hp
  obtain ⟨hd',ha',hn'⟩ := hb (closedBall_subset_closedBall (min_le_left _ _) hp)
  exact ⟨hd',ha'.differentiableAt,le_of_lt hn'⟩

theorem rates {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun β : Sensitivity => Real.exp (-(β*δ))) atTop (𝓝 0) ∧
    Tendsto (fun β : Sensitivity => 2 * β * Real.exp (-(β*δ))) atTop (𝓝 0) := by
  have ht := (NNReal.tendsto_coe_atTop.2 (tendsto_id (α := Sensitivity))).atTop_mul_const hδ
  refine ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp ht,?_⟩
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (2/δ)
  simp only [Function.comp_def,pow_one,mul_zero] at hh
  apply hh.congr
  intro β
  simp only [id_eq]
  field_simp [hδ.ne']

end Figure
end CQL.Cycling.Robust
