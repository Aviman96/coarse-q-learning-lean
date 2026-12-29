module

public import CQL.Welfare.Benchmark

/-!
# Welfare statistics in joint coordinates

24 December, Appendix F.2 (source lines 6170–6176) and Main Proposition 5.
The first coordinate is valuation, the second is retained frequency.
The physical averaging horizon counts observations and excludes prior mass.
-/

@[expose] public section

noncomputable section

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The statistic H evaluated at a joint state (v,x). -/
def welfareStatistic (z : Valuation S × Valuation S) : ℝ :=
  ∑ s, z.2 s * z.1 s

/-- Expected reward W^β under the current logit profile, lifted to joint states. -/
def expectedWelfare (T : ReducedTree S) (β : Sensitivity) (z : Valuation S × Valuation S) : ℝ :=
  welfare T (logitProfile T.support β z.1)

/-- The realized average through the first N physical observations.
The totalized value at zero is irrelevant to all limits. -/
protected def realizedWelfare (r : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N, r k) / (N : ℝ)

end CQL
