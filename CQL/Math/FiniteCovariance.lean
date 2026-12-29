module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Finite real expectations and covariances, as used in Appendix D, equation (D.3). -/

@[expose] public section

noncomputable section

namespace CQL

variable {I : Type*} [Fintype I]

/-- Expectation with respect to the supplied finite weights. -/
def finiteExpectation (w f : I → ℝ) : ℝ := ∑ i, w i * f i

/-- Covariance with respect to the same weights in all three expectations. -/
def finiteCovariance (w f h : I → ℝ) : ℝ :=
  finiteExpectation w (fun i => f i * h i) - finiteExpectation w f * finiteExpectation w h

/-- Subtracting the weighted mean gives zero expectation when the weights sum to one. -/
theorem finiteExpectation_centered (w f : I → ℝ) (hw : ∑ i, w i = 1) :
    finiteExpectation w (fun i => f i - finiteExpectation w f) = 0 := by
  simp only [finiteExpectation, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw,
    one_mul, sub_self]

theorem finiteCovariance_eq_centered (w f h : I → ℝ) :
    finiteCovariance w f h = finiteExpectation w (fun i => (f i - finiteExpectation w f) * h i) := by
  unfold finiteCovariance finiteExpectation
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end CQL
