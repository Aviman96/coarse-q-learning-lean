module

public import CQL.Folds.RegularProjection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Simultaneous regularity on the full real sensitivity line

For a fixed analytic assessment, almost every pair of shifts and
scales gives a regular augmented equation at every singular root.
The null set is taken before the valuation and sensitivity.
-/

@[expose] public section
noncomputable section
namespace CQL.Folds
open Function MeasureTheory Module
variable {ι : Type*} [Fintype ι]

def Good (H : Assessment ι) : Prop :=
  ∀ x, H x = 0 → stateDet H x = 0 → foldJacobian H x ≠ 0

theorem good_scale [DecidableEq ι] {g : Assessment ι}
    (hg : ∀ x, AnalyticAt ℝ g x) (μ : Measure ((ι → ℝ) × (ι → ℝ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, Good (residual g p.1 p.2) := by
  have hf : finrank ℝ (Rows (Plane ι) ι) = finrank ℝ ((ι → ℝ) × (ι → ℝ)) + 1 := by
    simp only [Rows,Plane,finrank_prod,finrank_self]
    omega
  have hd : ContDiff ℝ 1 (rowsDet (stateMatrix g)) :=
    contDiff_iff_contDiffAt.mpr fun x => (analytic_rows hg x).contDiffAt
  have hl : ContDiff ℝ 1 (scaleMap g) :=
    contDiff_iff_contDiffAt.mpr fun x => (analytic_scale hg x).contDiffAt
  filter_upwards [projection_regular μ hf (rowsDet_separate _) (rowsDet_zero _) hd hl] with p hp
  intro x hx hz
  have he : scaleMap g (x,p.2) = p := by
    change x.1 - (p.2 * g x + p.1) = 0 at hx
    refine Prod.ext ?_ rfl
    change x.1 - p.2 * g x = p.1
    rw [sub_eq_zero.mp hx,add_sub_cancel_left]
  rw [residual_det x (hg x).differentiableAt] at hz
  exact foldJacobian_ne_zero_iff.mpr (fixed_scale hg _ _ _ (hp (x,p.2) he hz))

end CQL.Folds
