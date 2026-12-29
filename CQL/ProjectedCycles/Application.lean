module

public import CQL.ProjectedCycles.Absorption
public import CQL.ProjectedCycles.Decay
public import CQL.ProjectedCycles.Calendar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Projection in the printed sufficient statistics

The plane has two free coordinates. Starting away from it introduces
an exponentially small correction in the ODE and a vanishing correction
along the observed interpolation. Harmonic learning time is retained.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}
open TableRelabel MeasureTheory Probability
universe a i w
variable {A : Type a} {S : Type i} {Ω : Type w} [Fintype A] [DecidableEq A]
  [Fintype S] [DecidableEq S] [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  {e : D.ActiveClass ≃ Classes}

namespace Centered

theorem read : centeredTable.readPlane = project := by
  funext z
  change (z.1 0 / (1/3),(z.1 2 - 1/3) / (1/3)) = (3 * z.1 0,3 * z.1 2 - 1)
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

theorem discrepancy : centeredTable.errors = errors := by
  have ha : centeredTable.a = 1/3 := rfl
  have hc : centeredTable.c = 1/3 := rfl
  have hu : centeredTable.u = 0 := rfl
  have hv : centeredTable.v = 1 := rfl
  have hw : centeredTable.w = -1 := rfl
  have hz : centeredTable.z = 3/2 := rfl
  have ht : centeredTable.t = -(3/2)/2 := rfl
  funext z i
  fin_cases i <;> simp [Θ.errors,errors,ha,hc,hu,hv,hw,hz,ht] <;> ring

theorem deterministic (hw : IsSufficientTrajectoryOn baseTree β Z (Ici 0)) :
    (∃ L, IsCompact L ∧ L ⊆ Square ∧ ∀ᶠ t in atTop, project (Z t) ∈ L) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ (0:ℝ),
      ‖centeredTable.forcing β (Z t)‖ ≤ B * Real.exp (-t)) ∧
    TracksAllWindows (centeredTable.reducedFlow β) (project ∘ Z) ∧
    ∀ t ≥ (0:ℝ), HasDerivWithinAt (project ∘ Z)
      (planarDrift β (project (Z t)) + centeredTable.forcing β (Z t)) (Ici 0) t := by
  rw [← read,← field]
  obtain ⟨hl,hh,ht⟩ := centeredTable.deterministic_filter hw
  exact ⟨hl,hh,ht,fun _ hu => centeredTable.forced_filter hw hu⟩

theorem projected_process (hb : (8:ℝ) < β) (rel : TableRelabel D.reducedTree baseTree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let W := state e ∘ sufficientInterpolation D X κ v₀ x
      let p := project ∘ W
      (∃ L, IsCompact L ∧ L ⊆ Square ∧ ∀ᶠ t in atTop, p t ∈ L) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ (0:ℝ),
        ‖centeredTable.forcing β (W t)‖ ≤ C * ‖errors (W t)‖) ∧
      Tendsto (errors ∘ W) atTop (𝓝 0) ∧
      Tendsto (centeredTable.forcing β ∘ W) atTop (𝓝 0) ∧
      TracksAllWindows (centeredTable.reducedFlow β) p ∧
      PlanarChains.Internal Square (planarDrift β) (realTimeLimits p)
        (centeredTable.reducedFlow β) ∧
      ∃ γ : ℝ → ℝ × ℝ, ∃ T > (0:ℝ), IsIntegralCurveOn γ (fun _ => planarDrift β) univ ∧
        Function.Periodic γ T ∧ (∃ t s, γ t ≠ γ s) ∧ range γ ⊆ Square ∧
        realTimeLimits p = range γ := by
  rw [← read,← discrepancy,← field]
  have h := (centered_full_cycle β hb).2.planar.toSourceData
  filter_upwards [filtered_errors (θ := centeredTable) rel hs hm,
    filtered_periodic h (centered_selection hb) rel hs hm] with x hx hy
  exact ⟨hy.1,hx.1,hx.2.1,hx.2.2,hy.2⟩

end Centered
end CQL.Cycling.Robust
