module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An algebraic obstruction at a purely imaginary characteristic root

December B.1(i), lines 2855–2875. If bA − I has a characteristic root
on the imaginary axis and the entries of A lie in a real subfield P,
then b is algebraic over P. We work directly with the root, avoiding
any multiplicity or diagonalizability hypothesis.
-/

@[expose] public section
noncomputable section
namespace CQL.ExpTangent
open Matrix Polynomial ComplexConjugate

theorem algebraic_real_part {P : Subfield ℝ} {w : ℂ} (h : IsAlgebraic P w) :
    IsAlgebraic P w.re := by
  have hc : IsAlgebraic P (conj w) :=
    h.algHom (Complex.conjAe.toAlgHom.restrictScalars P)
  have he := h.add hc
  rw [Complex.add_conj] at he
  let f := IsScalarTower.toAlgHom P ℝ ℂ
  have hr : IsAlgebraic P (2 * w.re) := (isAlgebraic_algHom_iff f f.injective).mp he
  have h2 : IsAlgebraic P (2 : ℝ) := by
    have h := isAlgebraic_algebraMap (A := ℝ) (1 : P)
    rw [map_one] at h
    simpa only [one_add_one_eq_two] using h.add h
  simpa only [← mul_assoc,inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),one_mul]
    using h2.inv.mul hr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem root_scaled {A : Matrix ι ι ℝ} {b : ℝ} {z : ℂ}
    (hb : b ≠ 0) (hz : z ∈ (b • A - 1).charpoly.aroots ℂ) :
    aeval ((z + 1) / (b : ℂ)) A.charpoly = 0 := by
  have he := (mem_aroots.mp hz).2
  rw [aeval_def,eval₂_eq_eval_map,← charpoly_map,eval_charpoly] at he ⊢
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have e : scalar ι z - (b • A - 1).map (algebraMap ℝ ℂ) =
      (b : ℂ) • (scalar ι ((z + 1) / (b : ℂ)) - A.map (algebraMap ℝ ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [scalar_apply]
      field_simp
      ring
    · simp [scalar_apply,h]
  rw [e,det_smul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hb')

theorem algebraic_of_imaginary_root {P : Subfield ℝ} {A : Matrix ι ι ℝ}
    (ha : ∀ i j, A i j ∈ P) {b : ℝ} {z : ℂ}
    (hz : z ∈ (b • A - 1).charpoly.aroots ℂ) (hr : z.re = 0) :
    IsAlgebraic P b := by
  by_cases hb : b = 0
  · subst b
    exact isAlgebraic_zero
  let M : Matrix ι ι P := Matrix.of fun i j => ⟨A i j,ha i j⟩
  have he : M.map (algebraMap P ℝ) = A := rfl
  have halg : IsAlgebraic P ((z + 1) / (b : ℂ)) := by
    refine ⟨M.charpoly,M.charpoly_monic.ne_zero,?_⟩
    rw [← aeval_map_algebraMap ℝ,← charpoly_map,he]
    exact root_scaled hb hz
  have h := algebraic_real_part halg
  rwa [Complex.div_ofReal_re,Complex.add_re,hr,Complex.one_re,zero_add,one_div,
    IsAlgebraic.inv_iff] at h

end CQL.ExpTangent
