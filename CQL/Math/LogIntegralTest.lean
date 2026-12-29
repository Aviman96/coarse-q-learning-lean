module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Integral test vector for a nonzero constant relation

Take a rational linear functional nonzero on one coordinate and clear
the finitely many denominators. Every integral row annihilating the
original coefficients then annihilates this nonzero integral vector.
-/

@[expose] public section
namespace CQL.ExpTangent

theorem integral_test {ι C : Type*} [Fintype ι] [Field C] [CharZero C] {c : ι → C}
    (hc : c ≠ 0) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ ∀ n : ι → ℤ, (∑ i, (n i : C) * c i) = 0 →
      (∑ i, a i * n i) = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ 0 := Function.ne_iff.mp hc
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hj
  obtain ⟨m,hm⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) (fun i => f (c i))
  have h (i : ι) : ∃ z : ℤ, (z : ℚ) = (m.val : ℚ) * f (c i) := by
    obtain ⟨z,hz⟩ := hm i
    rw [zsmul_eq_mul] at hz
    exact ⟨z,hz⟩
  choose a ha using h
  refine ⟨a,?_,?_⟩
  · intro hn
    have hm0 : 0 < m.val := m.property
    have h0 := ha j
    rw [hn,Pi.zero_apply,Int.cast_zero,hf,mul_one] at h0
    exact (ne_of_gt hm0) (by exact_mod_cast h0.symm)
  · intro n hn
    simp only [← zsmul_eq_mul] at hn
    have h0 := congrArg f hn
    simp only [map_sum,map_zsmul,map_zero] at h0
    simp only [zsmul_eq_mul] at h0
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum,Int.cast_zero]
    calc
      _ = (m.val : ℚ) * ∑ i, (n i : ℚ) * f (c i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Int.cast_mul,ha i,mul_assoc,mul_comm (f (c i))]
      _ = 0 := by rw [h0,mul_zero]

end CQL.ExpTangent
