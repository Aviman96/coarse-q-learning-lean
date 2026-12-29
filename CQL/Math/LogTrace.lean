module

public import CQL.Math.LogTraceContract
public import CQL.Math.LogTraceBasis
public import CQL.Math.LogTraceDerivation
public import CQL.Math.LogTraceNorm

/-!
# Reduction of a logarithmic differential identity to one variable

This implements the transcendental test from Step 3 of the alternative
argument for December B.1(i). The polynomial degree calculation is
the explicit premise `RationalDegree`. All exponents are tested using
the same extension and the same integer weights.
-/

namespace CQL.ExpTangent

open IntermediateField Differential

namespace LogTrace

/-- The norm acts on an arbitrary Laurent monomial lying in the base
field with precisely the same multiplicity as the trace of a scalar. -/
public theorem norm_monomial {ι : Type*} [Fintype ι] {E K : Type*}
    [Field E] [Field K] [Algebra E K] [FiniteDimensional E K]
    (z : ι → K) (a : ι → ℤ) (x : E)
    (h : (∏ i, z i ^ a i) = algebraMap E K x) :
    (∏ i, Algebra.norm E (z i) ^ a i) = x ^ Module.finrank E K := by
  simpa only [map_prod, Algebra.norm_zpow, Algebra.norm_algebraMap] using
    congrArg (Algebra.norm E) h

private theorem as_field_derivation {F K : Type*} [Field F] [Field K] [Algebra F K]
    (d : Derivation ℤ K K) (hd : ∀ a : F, d (algebraMap F K a) = 0) :
    ∃ δ : Derivation F K K, ∀ x : K, δ x = d x := by
  let f : K →ₗ[F] K := {
    toFun := d
    map_add' := d.map_add
    map_smul' := by
      intro c a
      change d (c • a) = c • d a
      rw [Algebra.smul_def, d.leibniz, hd, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def] }
  exact ⟨Derivation.mk' f d.leibniz, fun _ ↦ rfl⟩

private theorem finite_test {ι : Type*} [Fintype ι] (hr : RationalDegree ι)
    {F K : Type} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    (t : K) (b : F) (c : ι → F) (z : ι → K)
    (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] (hz : ∀ i, z i ≠ 0)
    (h : ∀ δ : Derivation F K K, algebraMap F K b * δ t =
      ∑ i, algebraMap F K (c i) * (δ (z i) / z i)) :
    ∃ n : ι → ℤ, b = 0 ∧ (∑ i, (n i : F) * c i) = 0 ∧
      ∀ a : ι → ℤ, (∏ i, z i ^ a i) = t → (∑ i, a i * n i) = (Module.finrank F⟮t⟯ K : ℤ) := by
  let E := F⟮t⟯
  obtain ⟨d, hdt, hdc⟩ := exists_simple_derivation ht
  let : Differential E := ⟨d⟩
  let : Differential K := differentialFiniteDimensional E K
  have : DifferentialAlgebra E K := differentialAlgebraFiniteDimensional
  have ht1 : t′ = 1 := by
    calc
      t′ = (algebraMap E K (AdjoinSimple.gen F t))′ := rfl
      _ = algebraMap E K (d (AdjoinSimple.gen F t)) := deriv_algebraMap _
      _ = 1 := by rw [hdt, map_one]
  have hF (a : F) : (algebraMap F K a)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply F E K, deriv_algebraMap]
    change algebraMap E K (d (algebraMap F E a)) = 0
    rw [hdc, map_zero]
  obtain ⟨δ, hδ⟩ := as_field_derivation Differential.deriv hF
  have hbase : algebraMap E K (algebraMap F E b) =
      ∑ i, algebraMap E K (algebraMap F E (c i)) * logDeriv (z i) := by
    simpa only [← IsScalarTower.algebraMap_apply, hδ, ht1, mul_one, logDeriv] using h δ
  have htrace := trace_logarithmic_sum (algebraMap F E b) (fun i ↦ algebraMap F E (c i))
    z hz hbase
  let y (i : ι) := algebraMap E K (Algebra.norm E (z i))
  have hy (i : ι) : y i ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap E K).injective).mpr (Algebra.norm_ne_zero_iff.mpr (hz i))
  have hmem (i : ι) : y i ∈ E := (Algebra.norm E (z i)).property
  have hrational : algebraMap F K ((Module.finrank E K : F) * b) =
      ∑ i, algebraMap F K (c i) * logDeriv (y i) := by
    simpa only [map_sum, map_mul, map_natCast, ← IsScalarTower.algebraMap_apply,
      ← logDeriv_algebraMap, y] using congrArg (algebraMap E K) htrace
  obtain ⟨n, hb, hc, hn⟩ := hr F K Differential.deriv t ((Module.finrank E K : F) * b)
    c y ht ht1 hF hy hmem hrational
  have hdpos : 0 < Module.finrank E K := Module.finrank_pos
  refine ⟨n, (mul_eq_zero.mp hb).resolve_left (Nat.cast_ne_zero.mpr hdpos.ne'), hc, ?_⟩
  intro a ha
  apply hn a (Module.finrank E K)
  have hgen : algebraMap E K (AdjoinSimple.gen F t) = t := rfl
  have he := norm_monomial (E := E) z a (AdjoinSimple.gen F t) ha
  simpa only [y, map_prod, map_zpow₀, map_pow, hgen] using
    congrArg (algebraMap E K) he

end LogTrace

/-- For an arbitrary transcendental test element, a single integral relation
over the constant subfield detects all Laurent monomials equal to it. -/
public theorem logarithmicRelation (ι : Type*) [Fintype ι] (hr : RationalDegree ι) :
    LogarithmicRelation ι := by
  intro K _ _ C t b c z hfg ht hz h
  obtain ⟨F, htF, hfin⟩ := LogTrace.exists_finite_simple_base hfg ht
  have hF (δ : Derivation F K K) : algebraMap F K (algebraMap C F b) * δ t =
      ∑ i, algebraMap F K (algebraMap C F (c i)) * (δ (z i) / z i) := by
    simp only [← IsScalarTower.algebraMap_apply]
    exact h (δ.restrictScalars C)
  obtain ⟨n, hb, hc, hn⟩ := LogTrace.finite_test hr t (algebraMap C F b)
    (fun i ↦ algebraMap C F (c i)) z htF hz hF
  refine ⟨n, (map_eq_zero_iff _ (algebraMap C F).injective).mp hb, ?_, ?_⟩
  · apply (algebraMap C F).injective
    simpa only [map_sum, map_mul, map_intCast, map_zero] using hc
  · intro a ha
    rw [hn a ha]
    exact Int.ofNat_ne_zero.mpr Module.finrank_pos.ne'

end CQL.ExpTangent
