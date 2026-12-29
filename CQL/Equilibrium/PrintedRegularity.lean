module

public import CQL.Equilibrium.BenchmarkSpectrum

/-!
# Printed sign and quantifier order in C.3

The normalized drift differentiates to Dg − I. The printed regularity
test uses I − Dg. Their kernels agree without a parity restriction.
-/

@[expose] public section
noncomputable section
namespace CQL.Regularity
open Set MeasureTheory Filter
variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity)

def PrintedRegular : Prop :=
  ∀ v, IsSVE T β v →
    LinearMap.det (LinearMap.id - (fderiv ℝ (assessment T β) v).toLinearMap) ≠ 0

theorem printed_iff : PrintedRegular T β ↔ Regular T β := by
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  have ker : LinearMap.ker (LinearMap.id - (fderiv ℝ (assessment T β) v).toLinearMap) =
      LinearMap.ker (normalizedJacobian T β v) := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change z - fderiv ℝ (assessment T β) v z = 0 ↔ fderiv ℝ (assessment T β) v z - z = 0
    rw [sub_eq_zero,sub_eq_zero,eq_comm]
  simp only [RegularAt,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,ker]

theorem fixed_payoff_regularity (H : MenuSupport S) (m : PositiveSimplex (Menu H)) :
    let P := constant H
    let G := {p : P.space | PrintedRegular (P.tree (m,p)) β}
    G ∈ residual P.space ∧ ∀ (μ : Measure P.space) [μ.IsAddHaarMeasure], ∀ᵐ p ∂μ, p ∈ G := by
  dsimp only
  simp_rw [printed_iff]
  exact ⟨(constant H).fixed_residual m β,(constant H).fixed_ae m β⟩

end CQL.Regularity
