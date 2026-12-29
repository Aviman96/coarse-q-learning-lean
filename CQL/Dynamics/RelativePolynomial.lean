module

public import CQL.Dynamics.RelativeCoordinates
public import CQL.Dynamics.RelativePair
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Trace and determinant of the relative pair

The removed eigenvalue contributes minus one to the trace and a factor
of one to the constant term of the characteristic polynomial.
-/

@[expose] public section
noncomputable section
namespace CQL.ThreeClass
open Polynomial

variable {S : Type*} [Fintype S]

section
variable [DecidableEq S]

theorem relative_roots (a : S) (A : Module.End ℝ (Valuation S)) (h : A 1 = 0) :
    complexCharacteristicRoots (A - 1) = complexCharacteristicRoots (relative a A) + {-1} := by
  have hx : (X + 1 : Polynomial ℝ) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ℝ)
  have hr : (X + 1 : Polynomial ℝ).aroots ℂ = {-1} := by
    rw [aroots_def, Polynomial.map_add, map_X, Polynomial.map_one, ← C_1, roots_X_add_C]
  rw [complexCharacteristicRoots, relative_polynomial a A h,
    aroots_mul (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero hx), hr]
  rfl

theorem two (hs : Fintype.card S = 3) (a : S) (A : Module.End ℝ (Valuation S)) :
    ∃ z w : ℂ, complexCharacteristicRoots (relative a A) = {z, w} := by
  apply Multiset.card_eq_two.mp
  rw [complexCharacteristicRoots, aroots_def, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map, LinearMap.charpoly_natDegree, Module.finrank_pi, other_card, hs]

end

theorem full_trace (L : Module.End ℝ (Valuation S)) :
    algebraMap ℝ ℂ (LinearMap.trace ℝ (Valuation S) L) = (complexCharacteristicRoots L).sum := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ (Valuation S)),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix, map_neg,
    ← Polynomial.nextCoeff_map_eq,
    (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic
      ((LinearMap.charpoly_monic L).map _), neg_neg]
  rfl

theorem pair_trace {L : Module.End ℝ (Valuation S)} {z w : ℂ}
    (he : complexCharacteristicRoots L = {z, w} + {-1}) :
    z + w = ((LinearMap.trace ℝ (Valuation S) L + 1 : ℝ) : ℂ) := by
  have ht := full_trace L
  rw [he, Complex.coe_algebraMap] at ht
  rw [Complex.ofReal_add, Complex.ofReal_one, ht]
  simp [← add_assoc]

theorem pair_prod {A : Module.End ℝ (Valuation S)} {z w : ℂ}
    (he : complexCharacteristicRoots (A - 1) = {z, w} + {-1}) :
    z * w = ((LinearMap.det (1 - A) : ℝ) : ℂ) := by
  let L := A - 1
  have h0 : L.charpoly.eval 0 = LinearMap.det (1 - A) := by
    rw [LinearMap.eval_charpoly, map_zero, zero_sub]
    exact congrArg LinearMap.det (neg_sub _ _)
  have hm := (IsAlgClosed.splits _).aeval_eq_prod_aroots_of_monic
      (LinearMap.charpoly_monic L) (0 : ℂ)
  change aeval (0 : ℂ) L.charpoly =
    (Multiset.map (fun x : ℂ => 0 - x) (complexCharacteristicRoots (A - 1))).prod at hm
  rw [← coeff_zero_eq_aeval_zero', coeff_zero_eq_eval_zero, h0, Complex.coe_algebraMap, he] at hm
  simpa using hm.symm

theorem full_pair {A : Module.End ℝ (Valuation S)} {z w : ℂ}
    (he : complexCharacteristicRoots (A - 1) = {z, w} + {-1})
    (hh : HyperbolicSpectrum (complexCharacteristicRoots (A - 1))) :
    Pair (LinearMap.trace ℝ (Valuation S) (A - 1) + 1)
      (LinearMap.det (1 - A)) z w := by
  exact ⟨pair_trace he, pair_prod he, hh z (by simp [he]), hh w (by simp [he])⟩

end CQL.ThreeClass
