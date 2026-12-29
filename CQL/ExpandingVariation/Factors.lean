module

public import CQL.Math.CharacteristicFactors
import Mathlib.Tactic.Ring

/-!
# Real polynomials for the two spectral sets

Pair each occurrence of a root with its conjugate, even for real
roots. This doubles the multiplicities for a real characteristic
polynomial. The product still annihilates the operator.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpandingVariation
open Polynomial Isolation
open scoped ComplexConjugate

def quadratic (z : ℂ) : ℝ[X] :=
  X^2 - C (2*z.re) * X + C (Complex.normSq z)

theorem split (z : ℂ) :
    (quadratic z).map (algebraMap ℝ ℂ) = (X-C z)*(X-C (conj z)) := by
  rw [quadratic,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,map_X,map_C,map_C]
  change X ^ 2 - C (↑(2 * z.re) : ℂ) * X + C (↑(Complex.normSq z) : ℂ) = _
  rw [← Complex.add_conj,← Complex.mul_conj,map_add,map_mul]
  ring

def realFactors (r : Multiset ℂ) : ℝ[X] := (r.map quadratic).prod

theorem complex_factors (r : Multiset ℂ) :
    (realFactors r).map (algebraMap ℝ ℂ) = factors r * factors (r.map conj) := by
  induction r using Multiset.induction_on with
  | empty => simp [realFactors,factors]
  | cons z r ih =>
    have hr : realFactors (z ::ₘ r) = quadratic z * realFactors r := by
      simp [realFactors]
    rw [hr,Polynomial.map_mul,split,ih]
    simp only [factors,Multiset.map_cons,Multiset.prod_cons]
    ring

theorem root_side {P : ℝ → Prop} {r : Multiset ℂ} {z : ℂ}
    (h : ∀ w ∈ r, P w.re) (hz : aeval z (realFactors r) = 0) : P z.re := by
  induction r using Multiset.induction_on with
  | empty => simp [realFactors] at hz
  | cons w r ih =>
    have hr : realFactors (w ::ₘ r) = quadratic w * realFactors r := by
      simp [realFactors]
    rw [hr,map_mul] at hz
    rcases mul_eq_zero.mp hz with he|he
    · have hw := h w (Multiset.mem_cons_self ..)
      rw [← eval_map_algebraMap,split,eval_mul,eval_sub,eval_X,eval_C,
        eval_sub,eval_X,eval_C] at he
      rcases mul_eq_zero.mp he with he|he
      · rw [sub_eq_zero.mp he]
        exact hw
      · rw [sub_eq_zero.mp he,Complex.conj_re]
        exact hw
    · exact ih (fun u hu => h u (Multiset.mem_cons_of_mem hu)) he

def positive (p : ℝ[X]) : ℝ[X] :=
  realFactors ((p.aroots ℂ).filter fun z => 0 < z.re)

def remaining (p : ℝ[X]) : ℝ[X] :=
  realFactors ((p.aroots ℂ).filter fun z => ¬0 < z.re)

theorem root_positive {p : ℝ[X]} {z : ℂ} (h : aeval z (positive p) = 0) : 0 < z.re :=
  root_side (P := fun x => 0 < x) (fun _ ha => (Multiset.mem_filter.mp ha).2) h

theorem root_remaining {p : ℝ[X]} {z : ℂ} (h : aeval z (remaining p) = 0) : ¬0 < z.re :=
  root_side (P := fun x => ¬0 < x) (fun _ ha => (Multiset.mem_filter.mp ha).2) h

theorem separated (p : ℝ[X]) : IsCoprime (positive p) (remaining p) := by
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).mpr fun z => ?_
  by_cases h : 0 < z.re
  · exact Or.inr fun hx => root_remaining hx h
  · exact Or.inl fun hx => h (root_positive hx)

theorem away (p : ℝ[X]) : IsCoprime (positive p) (X + 1) := by
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).mpr fun z => ?_
  by_cases h : z = -1
  · subst z
    exact Or.inl fun hx => (not_lt.mpr (by rw [Complex.neg_re,Complex.one_re]; exact neg_nonpos.mpr zero_le_one)) (root_positive hx)
  · exact Or.inr (by simpa [← eq_neg_iff_add_eq_zero] using h)

theorem divides {p : ℝ[X]} (hp : Monic p) : p ∣ positive p * remaining p := by
  have he : positive p * remaining p = realFactors (p.aroots ℂ) := by
    unfold positive remaining realFactors
    rw [← Multiset.prod_add,← Multiset.map_add,Multiset.filter_add_not]
  rw [he,← map_dvd_map' (algebraMap ℝ ℂ),complex_factors]
  have h : p.map (algebraMap ℝ ℂ) = factors (p.aroots ℂ) :=
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (hp.map _)
  exact h ▸ dvd_mul_right _ _

end CQL.ExpandingVariation
