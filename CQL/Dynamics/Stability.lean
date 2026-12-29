module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Stability of forward trajectories relative to their phase space

Article p. 15, line 544, and Propositions A.7–A.8, appendix pp. 51–52.
A local exponential estimate uses uniform constants on a neighborhood.
Every assertion about starts includes existence and ranges over every
forward solution from that start.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace CQL

variable {E : Type*}

/-- There exists a forward solution from `q`, and all such solutions satisfy `P`. -/
def AllForwardFrom (sol : (ℝ → E) → Set ℝ → Prop) (q : E) (P : (ℝ → E) → Prop) : Prop :=
  (∃ γ : ℝ → E, γ 0 = q ∧ sol γ (Ici 0)) ∧
    ∀ γ : ℝ → E, γ 0 = q → sol γ (Ici 0) → P γ

variable [PseudoMetricSpace E]

/-- Lyapunov stability with initial states restricted to the model's phase space. -/
def LyapunovStable (D : Set E) (sol : (ℝ → E) → Set ℝ → Prop) (p : E) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q ∈ D, dist q p < δ →
    AllForwardFrom sol q (fun γ => ∀ t ≥ (0 : ℝ), dist (γ t) p < ε)

/-- Local asymptotic stability, including Lyapunov stability and convergence to the point. -/
def LocallyAsymptoticallyStable (D : Set E) (sol : (ℝ → E) → Set ℝ → Prop) (p : E) : Prop :=
  LyapunovStable D sol p ∧ ∃ δ > (0 : ℝ), ∀ q ∈ D, dist q p < δ →
    AllForwardFrom sol q (fun γ => Tendsto γ atTop (𝓝 p))

/-- One neighborhood, prefactor and positive exponential rate for all its starts. -/
def LocallyExponentiallyStable (D : Set E) (sol : (ℝ → E) → Set ℝ → Prop) (p : E) : Prop :=
  ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ α > (0 : ℝ), ∀ q ∈ D, dist q p < δ →
    AllForwardFrom sol q (fun γ => ∀ t ≥ (0 : ℝ), dist (γ t) p ≤ C * Real.exp (-(α * t)) * dist q p)

end CQL
