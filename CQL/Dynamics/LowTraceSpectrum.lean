module

public import CQL.Dynamics.LocalSpectrum
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# December D.11, real trace and expanding directions

At any valuation, absence of an expanding normalized root bounds the real
trace of the assessment derivative. Complex roots count with multiplicity.
At an SVE the joint Jacobian is on the relative simplex tangent (A.7).
-/

@[expose] public section
noncomputable section

namespace CQL.HighSingleton

private theorem sum_re_nonpos {r : Multiset ℂ} (h : ∀ w ∈ r, w.re ≤ 0) : r.sum.re ≤ 0 := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons a r ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    exact add_nonpos (h a (Multiset.mem_cons_self _ _))
      (ih fun w hw => h w (Multiset.mem_cons_of_mem hw))

theorem trace_nonpos_of_roots {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : Module.End ℝ E)
    (h : ∀ w ∈ complexCharacteristicRoots L, w.re ≤ 0) :
    LinearMap.trace ℝ E L ≤ 0 := by
  classical
  have eq : algebraMap ℝ ℂ (LinearMap.trace ℝ E L) = (complexCharacteristicRoots L).sum := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ E),
      Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix, map_neg,
      ← Polynomial.nextCoeff_map_eq,
      (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
        ((LinearMap.charpoly_monic L).map _), neg_neg]
    rfl
  have hn := sum_re_nonpos h
  rw [← eq, Complex.coe_algebraMap, Complex.ofReal_re] at hn
  exact hn

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

/-- D.11, lines 4843–4844. Roots on the imaginary axis are allowed. -/
theorem assessment_trace_le_card
    (h : ∀ w ∈ complexCharacteristicRoots (normalizedJacobian T β v), w.re ≤ 0) :
    LinearMap.trace ℝ (Valuation S) (fderiv ℝ (assessment T β) v).toLinearMap ≤
      (Fintype.card S : ℝ) := by
  have hn := trace_nonpos_of_roots _ h
  change LinearMap.trace ℝ (Valuation S)
    ((fderiv ℝ (assessment T β) v).toLinearMap - LinearMap.id) ≤ 0 at hn
  rw [map_sub, LinearMap.trace_id, Module.finrank_pi, sub_nonpos] at hn
  exact hn

/-- Coordinate expression for the trace in the canonical basis. -/
theorem assessment_trace_diagonal :
    LinearMap.trace ℝ (Valuation S) (fderiv ℝ (assessment T β) v).toLinearMap =
      ∑ i, fderiv ℝ (assessment T β) v (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ S)]
  simp [Matrix.trace]

end CQL.HighSingleton
