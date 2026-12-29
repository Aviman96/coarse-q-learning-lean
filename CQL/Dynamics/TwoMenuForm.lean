module

public import CQL.Dynamics.SmoothFields

/-! December 24, Appendix C.6, lines 3989–4018, physical p. 77.
Common scalar representation of shared-class propensities and targets
on a valuation set with the outside coordinates fixed. -/

@[expose] public section
noncomputable section

namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The nondegenerate two-menu formulas on a specified valuation set.
The scalar H and Q are evaluated at a strictly positive exponential sum. -/
structure TwoMenuForm (T : ReducedTree S) (β : Sensitivity) (U : Set (Valuation S)) where
  I : Finset S
  ne : I.Nonempty
  a : Valuation S
  b : Valuation S
  H : ℝ → ℝ
  Q : ℝ → ℝ
  pos : 0 < (β : ℝ)
  Hpos : ∀ s, 0 < s → 0 < H s
  Hcont : ContinuousOn H (Set.Ioi 0)
  Qmono : StrictMonoOn Q (Set.Ioi 0)
  Qsmooth : ContDiffOn ℝ 1 Q (Set.Ioi 0)
  outside : ∀ i ∉ I, ∃ d : ℝ, ∀ v ∈ U, assessment T β v i = d
  rates : ∀ v ∈ U, ∀ i ∈ I, propensity T β v i =
    Real.exp ((β:ℝ)*v i) * H (∑ j ∈ I, Real.exp ((β:ℝ)*v j))
  targets : ∀ v ∈ U, ∀ i ∈ I, assessment T β v i =
    a i + b i * Q (∑ j ∈ I, Real.exp ((β:ℝ)*v j))
  dense : Dense {y : ℝ | Q (∑ j ∈ I, Real.exp ((β:ℝ)*(a j + b j*y))) ≠ y}

end CQL
