module

public import CQL.Math.LogDegreeContract
import CQL.Math.LogDifferentials
import Mathlib.Tactic.Ring

/-!
# Degrees and logarithmic derivatives over a simple transcendental extension

The univariate calculation in Step 3 of the alternative argument for December B.1(i).
Multiply by the variable before clearing denominators. The resulting rational functions
are regular at infinity, with values there given by signed differences of degrees.
-/

namespace CQL.ExpTangent
open Polynomial

variable {F L : Type*} [Field F] [Field L] [Algebra F L]
variable {t x y : L} {b c d : F}

/-- At a transcendental parameter, `x` has a representation regular at infinity
with value `c` there. The coefficient is taken at the denominator's degree,
including when the numerator has smaller degree or is zero. -/
private def ValueAtInfinity (t x : L) (c : F) : Prop :=
  ∃ p q : F[X], q ≠ 0 ∧ p.natDegree ≤ q.natDegree ∧
    p.coeff q.natDegree = c * q.leadingCoeff ∧ aeval t p = x * aeval t q

private theorem ValueAtInfinity.zero (t : L) : ValueAtInfinity t 0 (0 : F) := by
  exact ⟨0, 1, one_ne_zero, by simp, by simp, by simp⟩

private theorem ValueAtInfinity.add (hx : ValueAtInfinity t x c) (hy : ValueAtInfinity t y d) :
    ValueAtInfinity t (x + y) (c + d) := by
  obtain ⟨p, q, hq, hp, hc, he⟩ := hx
  obtain ⟨r, s, hs, hr, hd, hf⟩ := hy
  refine ⟨p * s + q * r, q * s, mul_ne_zero hq hs, ?_, ?_, ?_⟩
  · rw [natDegree_mul hq hs]
    exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le hp le_rfl)
      (natDegree_mul_le_of_le le_rfl hr)
  · rw [natDegree_mul hq hs, coeff_add, coeff_mul_add_eq_of_natDegree_le hp le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl hr, hc, hd, coeff_natDegree, coeff_natDegree,
      leadingCoeff_mul]
    ring
  · rw [map_add, map_mul, map_mul, map_mul, he, hf]
    ring

private theorem ValueAtInfinity.scale (hx : ValueAtInfinity t x c) (b : F) :
    ValueAtInfinity t (algebraMap F L b * x) (b * c) := by
  obtain ⟨p, q, hq, hp, hc, he⟩ := hx
  refine ⟨C b * p, q, hq, (natDegree_C_mul_le _ _).trans hp, ?_, ?_⟩
  · rw [coeff_C_mul, hc, mul_assoc]
  · rw [map_mul, aeval_C, he, mul_assoc]

private theorem ValueAtInfinity.sub (hx : ValueAtInfinity t x c) (hy : ValueAtInfinity t y d) :
    ValueAtInfinity t (x - y) (c - d) := by
  simpa only [map_neg, map_one, neg_one_mul, sub_eq_add_neg] using hx.add (hy.scale (-1))

private theorem ValueAtInfinity.weighted {ι : Type*} (s : Finset ι) (c : ι → F)
    {f : ι → L} {d : ι → F} (h : ∀ i, ValueAtInfinity t (t * f i) (d i)) :
    ValueAtInfinity t (t * ∑ i ∈ s, algebraMap F L (c i) * f i) (∑ i ∈ s, c i * d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ValueAtInfinity.zero (F := F) t
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mul_add, mul_left_comm t]
    exact ((h i).scale (c i)).add ih

/-- An affine polynomial regular at infinity is constant. Comparing coefficients at
degrees `deg q + 1` and `deg q` also identifies its value. -/
private theorem ValueAtInfinity.affine (hx : ValueAtInfinity t x c) (ht : Transcendental F t)
    (h : x = algebraMap F L b * t + algebraMap F L d) : b = 0 ∧ c = d := by
  obtain ⟨p, q, hq, hp, hc, he⟩ := hx
  have heq : p = C b * (X * q) + C d * q := by
    apply (transcendental_iff_injective.mp ht)
    rw [he, h, map_add, map_mul, map_mul, map_mul, aeval_C, aeval_X, aeval_C, add_mul, mul_assoc]
  have hlead := leadingCoeff_ne_zero.mpr hq
  have hb : b = 0 := by
    have hz := coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.lt_succ_self _))
    rw [heq, coeff_add, coeff_C_mul, coeff_X_mul, coeff_natDegree, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), mul_zero, add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right hlead
  refine ⟨hb, mul_right_cancel₀ hlead ?_⟩
  rw [← hc, heq, hb, map_zero, zero_mul, zero_add, coeff_C_mul, coeff_natDegree]

private theorem coeff_X_derivative (p : F[X]) (k : ℕ) :
    (X * derivative p).coeff k = (k : F) * p.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

variable (D : Derivation F L L)

/-- This coefficient identity applies also to nonzero constants. -/
private theorem polynomial_log_value (hDt : D t = 1) (p : F[X]) (hp : aeval t p ≠ 0) :
    ValueAtInfinity t (t * logD D (aeval t p)) (p.natDegree : F) := by
  refine ⟨X * derivative p, p, fun h => hp (by rw [h, map_zero]), ?_, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_X_derivative, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  · rw [coeff_X_derivative, coeff_natDegree]
  · rw [map_mul, aeval_X, logD, D.map_aeval, hDt, smul_eq_mul, mul_one, mul_assoc,
      div_mul_cancel₀ _ hp]

private theorem rational_log_value (hDt : D t = 1) (hy : y ≠ 0)
    (hyF : y ∈ IntermediateField.adjoin F ({t} : Set L)) :
    ∃ n : ℤ, ValueAtInfinity t (t * logD D y) (n : F) := by
  obtain ⟨p, q, he⟩ := (IntermediateField.mem_adjoin_simple_iff F y).mp hyF
  rw [he] at hy
  obtain ⟨hp, hq⟩ := div_ne_zero_iff.mp hy
  refine ⟨(p.natDegree : ℤ) - q.natDegree, ?_⟩
  rw [he, logD_div D hp hq, mul_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact (polynomial_log_value D hDt p hp).sub (polynomial_log_value D hDt q hq)

/-- Differentiate the asserted product before applying the same coefficient
calculation to the integer weights. No coprimality hypotheses are needed. -/
private theorem monomial_degree [CharZero F] (ht : Transcendental F t) (hDt : D t = 1)
    {ι : Type*} [Fintype ι] {y : ι → L} (hy : ∀ i, y i ≠ 0) {n : ι → ℤ}
    (hn : ∀ i, ValueAtInfinity t (t * logD D (y i)) (n i : F))
    (a : ι → ℤ) (m : ℕ) (h : (∏ i, y i ^ a i) = t ^ m) :
    (∑ i, a i * n i) = (m : ℤ) := by
  have he : CQL.ExpTangent.monomial y a = t ^ (m : ℤ) := by
    rw [zpow_natCast]
    exact h
  have hlog := (logD_monomial D hy a).symm
  rw [he, logD_zpow D ht.ne_zero] at hlog
  simp only [zsmul_eq_mul, Int.cast_natCast] at hlog
  have hw := ValueAtInfinity.weighted Finset.univ (fun i => (a i : F)) hn
  have hsum : t * ∑ i, algebraMap F L (a i : F) * logD D (y i) =
      algebraMap F L 0 * t + algebraMap F L (m : F) := by
    simp only [map_intCast, map_zero, zero_mul, zero_add, map_natCast]
    rw [hlog, logD, hDt, mul_left_comm, mul_one_div_cancel ht.ne_zero, mul_one]
  apply Int.cast_injective (α := F)
  rw [Int.cast_sum, Int.cast_natCast]
  simp only [Int.cast_mul]
  exact (hw.affine ht hsum).2

/-- If a linear combination over the base field of logarithmic derivatives of nonzero
rational functions is constant, that constant is zero. The signed degrees satisfy both
the weighted identity and all monomial relations with a natural power of the parameter. -/
public theorem rationalDegree (ι : Type*) [Fintype ι] : RationalDegree ι := by
  intro F L _ _ _ _ _ δ t b c y ht hδt hδF hy hyF h
  let D : Derivation F L L := Derivation.mk' {
    toFun := δ
    map_add' := δ.map_add
    map_smul' := by
      intro r z
      rw [Algebra.smul_def, δ.leibniz, hδF, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]
      rfl }
    δ.leibniz
  have hDt : D t = 1 := hδt
  choose n hn using fun i => rational_log_value D hDt (hy i) (hyF i)
  have hw := ValueAtInfinity.weighted Finset.univ c hn
  have hsum : t * ∑ i, algebraMap F L (c i) * logD D (y i) =
      algebraMap F L b * t + algebraMap F L 0 := by
    rw [h, map_zero, add_zero, mul_comm t]
    rfl
  obtain ⟨hb, hc⟩ := hw.affine ht hsum
  refine ⟨n, hb, ?_, monomial_degree D ht hDt hy hn⟩
  simpa only [mul_comm] using hc

end CQL.ExpTangent
