module

public import CQL.Examples.CyclingJointLinearization
import Mathlib.Tactic.FinCases

/-!
# The open domain of the physical five-dimensional field

All three discrepancy coordinates are allowed to vary freely. The
first two chart coordinates encode the positive frequencies. The
drift is analytic on this full domain, without a projection of the
starting data onto the invariant plane.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Monodromy
open Real Set Filter
open scoped Topology ContDiff
variable {β : Sensitivity} {u v : JointChart} {t P : ℝ}

abbrev Normal := Valuation Classes

def admissible : Set JointChart := {z | z.1 ∈ chartDomain}

theorem open_chart : IsOpen admissible := isOpen_chartDomain.preimage continuous_fst

theorem chart_actual (β : Sensitivity) (hu : u ∈ admissible) :
    chartState u ∈ sufficientStateDomain Classes ∧ chartCoordinates (chartState u) = u ∧
    chartVelocity (sufficientDrift baseTree β (chartState u)) = chartDrift β u :=
  ⟨(chartState_admissible u).mpr hu,chartCoordinates_chartState u,chart_actualDrift β u hu⟩

theorem analytic_state : ContDiff ℝ ω chartState := by
  apply ContDiff.prodMk <;> apply contDiff_pi.mpr <;> intro i <;>
    fin_cases i <;> dsimp [chartState,planePoint] <;> fun_prop

theorem analytic_drift (β : Sensitivity) : AnalyticOnNhd ℝ (chartDrift β) admissible := by
  intro z hz
  have hm := (chartState_admissible z).mpr hz
  have hv : ContDiffAt ℝ ω (fun u : JointChart => (chartState u).2 / (chartState u).1) z := by
    refine contDiffAt_pi.mpr (fun i => ?_)
    exact (contDiffAt_pi.mp analytic_state.snd.contDiffAt i).div
      (contDiffAt_pi.mp analytic_state.fst.contDiffAt i) (hm.1.1 i).ne'
  have hu : ContDiff ℝ ω (shares β) := by unfold shares; fun_prop
  exact ((hu.contDiffAt.comp z hv).sub contDiffAt_fst).prodMk contDiffAt_snd.neg
    |>.analyticAt

end CQL.Cycling.Monodromy
