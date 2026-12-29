module

public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-!
# Logarithmic derivatives and the field norm

The field extension need not be normal. Every embedding used in the
norm and trace formulae factors through the same finite normal closure.
This retains the actual products needed in Step 3 of the all-trees note
for December B.1(i), including their multiplicities.
-/

namespace CQL.ExpTangent.LogTrace

open IntermediateField Differential

variable {E K : Type*} [Field E] [CharZero E] [Field K] [Algebra E K]
    [FiniteDimensional E K] [Differential E] [Differential K] [DifferentialAlgebra E K]

/-- Taking the logarithmic derivative of the norm computes the trace of the
logarithmic derivative. The derivations agree on the base field. -/
public theorem logDeriv_norm (x : K) (hx : x ≠ 0) :
    logDeriv (Algebra.norm E x) = Algebra.trace E K (logDeriv x) := by
  let A := AlgebraicClosure E
  let N := normalClosure E K A
  let f (σ : K →ₐ[E] A) : K →ₐ[E] N :=
    σ.codRestrict N.toSubalgebra fun y ↦ σ.fieldRange_le_normalClosure ⟨y, rfl⟩
  have hn : algebraMap E N (Algebra.norm E x) = ∏ σ : K →ₐ[E] A, f σ x := by
    apply (algebraMap N A).injective
    rw [← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings, map_prod]
    rfl
  have hσ (σ : K →ₐ[E] A) (_ : σ ∈ Finset.univ) : f σ x ≠ 0 :=
    (map_ne_zero_iff (f σ) (f σ).injective).mpr hx
  apply (algebraMap E A).injective
  rw [trace_eq_sum_embeddings, IsScalarTower.algebraMap_apply E N A,
    ← logDeriv_algebraMap, hn, logDeriv_prod _ _ _ hσ, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h : f σ (logDeriv x) = logDeriv (f σ x) := by
    rw [logDeriv, logDeriv, map_div₀, algHom_deriv' (f σ) (f σ).injective]
  rw [← h]
  rfl

/-- Trace an identity with coefficients in the base field. The multiplicity
on the left is precisely the degree used by the norm on every monomial. -/
public theorem trace_logarithmic_sum {ι : Type*} [Fintype ι]
    (b : E) (c : ι → E) (z : ι → K) (hz : ∀ i, z i ≠ 0)
    (h : algebraMap E K b = ∑ i, algebraMap E K (c i) * logDeriv (z i)) :
    (Module.finrank E K : E) * b = ∑ i, c i * logDeriv (Algebra.norm E (z i)) := by
  have he := congrArg (Algebra.trace E K) h
  rw [Algebra.trace_algebraMap, nsmul_eq_mul, map_sum] at he
  refine he.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← Algebra.smul_def, map_smul, smul_eq_mul, logDeriv_norm (z i) (hz i)]

end CQL.ExpTangent.LogTrace
