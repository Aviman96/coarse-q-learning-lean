module

public import CQL.Quotient.StableLine
public import CQL.Quotient.Reverse
public import CQL.Examples.RobustFocus
public import CQL.Examples.CyclingJointSpectrum
public import CQL.Probability.CenteredNonconvergence
import CQL.Welfare.RobustBenchmarks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The two ranges in Proposition E.5

December 24, p. 102, lines 5722–5724 and 5745–5747. The source and
stable-line results are simultaneous on every joint source range. The
centered result is separate and uses the strict cutoff eight.
-/

@[expose] public section

noncomputable section

open Set Filter Module
open scoped Topology

namespace CQL.Cycling.Robust

/-- The equilibrium, hyperbolic source, nonlinear repulsion and global
stable set in the normalized system. -/
structure GapSourceLine (θ : Θ) (β : Sensitivity) (V : Valuation Classes) : Prop where
  equilibrium : IsSVE θ.tree β V
  unique : ∀ g, θ.gapField β g = 0 ↔ g = gaps V
  positive : ∀ z ∈ complexCharacteristicRoots
    (fderiv ℝ (θ.gapField β) (gaps V)).toLinearMap, 0 < z.re
  reverse : LocallyExponentiallyStable univ
    (fun γ I => IsIntegralCurveOn γ (fun _ => -(θ.gapField β)) I) (gaps V)
  exit : ∃ r > (0 : ℝ), ∀ γ, IsIntegralCurveOn γ (fun _ => θ.gapField β) (Ici 0) →
    γ 0 ≠ gaps V → ∀ᶠ t in atTop, r ≤ dist (γ t) (gaps V)
  stable : {W | Tendsto (fun t => normalizedFlow θ.tree β t W) atTop (𝓝 V)} =
    {W | ∃ d : ℝ, W = fun i => V i + d}
  criterion : ∀ v, IsNormalizedTrajectoryOn θ.tree β v (Ici 0) →
    (Tendsto v atTop (𝓝 V) ↔ ∃ d : ℝ, v 0 = fun i => V i + d)

theorem Θ.gap_source_line (θ : Θ) {β : Sensitivity} {V : Valuation Classes}
    (hV : IsSVE θ.tree β V) (hu : ∀ W, IsSVE θ.tree β W → W = V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re) :
    GapSourceLine θ β V := by
  obtain ⟨hu',hs'⟩ := θ.quotient_source hV hu hs
  obtain ⟨R⟩ := θ.gap_repeller hV hs
  exact ⟨hV,hu',hs',R.reverse_stable (θ.analyticOnNhd_gapField β),
    θ.gap_exit hV hs, θ.stable_line hV hs, fun _ => θ.stable_iff_shift hV hs⟩

/-- Pointwise transfer keeps any common neighborhood and inclusive
threshold of joint uniqueness and a planar source unchanged. -/
theorem gap_source_same_range {U : Set Θ} {b : Sensitivity}
    (h : ∀ θ ∈ U, ∀ β ≥ b, (∃! V, IsSVE θ.tree β V) ∧
      ∀ V, IsSVE θ.tree β V → ∀ z ∈ complexCharacteristicRoots
        (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re) :
    ∀ θ ∈ U, ∀ β ≥ b, (∃! V, IsSVE θ.tree β V) ∧
      ∀ V, IsSVE θ.tree β V → GapSourceLine θ β V := by
  intro θ hθ β hβ
  obtain ⟨hu,hs⟩ := h θ hθ β hβ
  exact ⟨hu, fun V hV => θ.gap_source_line hV (fun _ hw => hu.unique hw hV) (hs V hV)⟩

/-- The sign conditions and the actual joint and normalized source
conclusions hold simultaneously on one open set with a common tail. -/
theorem uniform_gap_source_line :
    ∃ U : Set Θ, IsOpen U ∧ plus ∈ U ∧
      ∃ b : Sensitivity, 0 < b ∧ ∀ θ ∈ U, ∀ β ≥ b,
        θ.w < θ.v ∧ θ.t < θ.z ∧ (∃! V, IsSVE θ.tree β V) ∧
        ∀ V, IsSVE θ.tree β V → SourceInstability θ β V ∧ GapSourceLine θ β V := by
  obtain ⟨U,hU,hplus,b,hb,h⟩ := uniform_source_instability
  refine ⟨U ∩ {θ | θ.Good}, hU.inter Θ.isOpen_good, ⟨hplus,Θ.good_plus⟩, b,hb,?_⟩
  intro θ hθ β hβ
  have hg : θ.Good := hθ.2
  obtain ⟨hu,hs⟩ := h θ hθ.1 β hβ
  refine ⟨hg.2.2.1,hg.2.2.2.1,hu,fun V hV => ⟨hs V hV,?_⟩⟩
  exact θ.gap_source_line hV (fun _ hw => hu.unique hw hV)
    (fun z hz => ((hs V hV).planar_source z hz).1)

/-- The general chart specializes to the exact centered planar derivative. -/
theorem centered_field_derivative (β : Sensitivity) :
    fderiv ℝ (centeredTable.field β) (shares β 0) = planarJacobian β := by
  apply ContinuousLinearMap.coe_injective
  apply (LinearMap.toMatrix (Basis.finTwoProd ℝ) (Basis.finTwoProd ℝ)).injective
  rw [centeredTable.field_derivative_matrix (centeredTable_fixed β), centeredTable_matrix,
    toMatrix_planarJacobian]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planarMatrix] <;> ring

/-- Both roots, including their algebraic multiplicities, at every β. -/
theorem centered_gap_roots (β : Sensitivity) :
    complexCharacteristicRoots (fderiv ℝ (centeredTable.gapField β) 0).toLinearMap =
      {positiveRoot β, negativeRoot β} := by
  have hz : IsSVE centeredTable.tree β 0 := isSVE_zero (3/2) β
  simpa only [map_zero, centered_field_derivative, planar_roots] using centeredTable.gap_roots hz

/-- Every sensitivity strictly greater than eight is admitted. -/
theorem centered_gap_source_line (β : Sensitivity) (hb : (8 : ℝ) < β) :
    (∀ V, IsSVE baseTree β V ↔ V = 0) ∧ GapSourceLine centeredTable β 0 := by
  refine ⟨(base_equilibrium β).1, centeredTable.gap_source_line
    (isSVE_zero (3/2) β) (fun W => ((base_equilibrium β).1 W).mp) ?_⟩
  rw [centered_field_derivative, ← (hasFDerivAt_planarDrift β).fderiv]
  exact (above_eight β hb).1

end CQL.Cycling.Robust
