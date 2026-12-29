module

public import CQL.Equilibrium.UniformEstimates

/-! December 24, Appendix B.5, (B.11)–(B.14), physical pp. 68–69.
A single closed ball and one pair of constants serve all of the estimates. -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Bounds for a strict menu selector. Different minimizing menus can have different
winners at the same valuation. The center estimates cover all classes. On the full
ball the exponentially small derivative bounds apply to winning rows and losing
columns, with the remaining block controlled by the linear row bound. -/
structure TiedBounds (T : ReducedTree S) (u : Valuation S) (a : Selector T.support)
    (r η C : ℝ) : Prop where
  radius_pos : 0 < r
  rate_pos : 0 < η
  const_pos : 0 < C
  gaps : ∀ v ∈ Metric.closedBall u r, ∀ i j, u i < u j → η ≤ v j - v i
  weights : ∀ (β : Sensitivity), 1 ≤ β → ∀ s : S,
    (∑ ω ∈ menusFor T.support s,
      |conditionalWeight T β u s ω - closestMenuWeight T u s ω|) ≤
        C * Real.exp (-((β : ℝ) * η))
  center : ∀ (β : Sensitivity), 1 ≤ β →
    ‖assessment T β u - closestAssessment T u‖ ≤ C * Real.exp (-((β : ℝ) * η))
  pin : ∀ (β : Sensitivity), 1 ≤ β → ∀ v ∈ Metric.closedBall u r,
    ∀ s ∈ WinningClasses a, |assessment T β v s - u s| ≤ C * Real.exp (-((β : ℝ) * η))
  winnerRow : ∀ (β : Sensitivity), 1 ≤ β → ∀ v ∈ Metric.closedBall u r,
    ∀ s ∈ WinningClasses a, (∑ k : S, |fderiv ℝ (assessment T β) v (Pi.single k 1) s|) ≤
      C * (β : ℝ) * Real.exp (-((β : ℝ) * η))
  loserCols : ∀ (β : Sensitivity), 1 ≤ β → ∀ v ∈ Metric.closedBall u r,
    ∀ (s : S) (I : Finset S), (∀ k ∈ I, k ∉ WinningClasses a) →
      (∑ k ∈ I, |fderiv ℝ (assessment T β) v (Pi.single k 1) s|) ≤
        C * (β : ℝ) * Real.exp (-((β : ℝ) * η))
  row : ∀ (β : Sensitivity), 1 ≤ β → ∀ v ∈ Metric.closedBall u r,
    ∀ s : S, (∑ k : S, |fderiv ℝ (assessment T β) v (Pi.single k 1) s|) ≤ C * (β : ℝ)

end CQL
