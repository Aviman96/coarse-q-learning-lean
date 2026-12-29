module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Discounted increments and their terminal sum

December 24, Appendix A, physical p. 59, lines 2627–2652.
The index of `D k` is the pre-menu date. It represents the manuscript's
`D_{k+1}`, so the sum at date `j` includes exactly the terms with `n ≤ k < j`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace CQL.TransverseEscape

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]

/-- Partial sum at date `j` of the discounted increments starting at date `n`. -/
def discountedPartial (n : ℕ) (D : ℕ → Ω → E) (j : ℕ) (x : Ω) : E :=
  ∑ k ∈ Finset.Ico n j, D k x

variable [NormedSpace ℝ E]

/-- Bounds after stopping, truncation, centering and discounting. No assumption
is made on increments prior to `n`. -/
structure DiscountedSteps (P : Measure Ω) (F : Filtration ℕ mΩ)
    (n : ℕ) (D : ℕ → Ω → E) (K : ℝ) : Prop where
  start : 1 ≤ n
  nonneg : 0 ≤ K
  adapted : ∀ k ≥ n, StronglyMeasurable[F (k + 1)] (D k)
  memLp : ∀ k ≥ n, MemLp (D k) 2 P
  center : ∀ k ≥ n, P[D k | F k] =ᵐ[P] 0
  jump : ∀ k ≥ n, ∀ᵐ x ∂P, ‖D k x‖ ^ 2 ≤ K / ((k : ℝ) + 1)
  variance : ∀ k ≥ n, ∀ᵐ x ∂P,
    P[fun y => ‖D k y‖ ^ 2 | F k] x ≤ K / ((k : ℝ) + 1) ^ 2

/-- Almost sure and mean-square convergence, and conditional moments at the
initial date. The variance lower bound uses only the first `n` increments and
can be invoked separately on any history event `G` known at date `n`. -/
structure DiscountedLimit (P : Measure Ω) (F : Filtration ℕ mΩ)
    (n : ℕ) (D : ℕ → Ω → E) (K : ℝ) (M : Ω → E) : Prop where
  ae : ∀ᵐ x ∂P, Tendsto (fun j => discountedPartial n D j x) atTop (𝓝 (M x))
  lp : Tendsto (fun j => eLpNorm (discountedPartial n D j - M) 2 P) atTop (𝓝 0)
  memLp_two : MemLp M 2 P
  memLp_four : MemLp M 4 P
  center : P[M | F n] =ᵐ[P] 0
  second : ∀ᵐ x ∂P, P[fun y => ‖M y‖ ^ 2 | F n] x ≤ K / (n : ℝ)
  fourth : ∀ᵐ x ∂P, P[fun y => ‖M y‖ ^ 4 | F n] x ≤ 11 * K ^ 2 / (n : ℝ) ^ 2
  lower : ∀ {G : Set Ω} {c : ℝ}, MeasurableSet[F n] G →
    (∀ k ∈ Finset.Ico n (2 * n), ∀ᵐ x ∂P,
      x ∈ G → c / (n : ℝ) ^ 2 ≤ P[fun y => ‖D k y‖ ^ 2 | F n] x) →
    ∀ᵐ x ∂P, x ∈ G → c / (n : ℝ) ≤ P[fun y => ‖M y‖ ^ 2 | F n] x

end CQL.TransverseEscape
