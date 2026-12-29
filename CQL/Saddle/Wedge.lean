module

public import CQL.Saddle.Outer
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exclusion of real rotation blocks

For a nonzero frequency the two columns in a real rotation
block cannot be proportional unless they both vanish.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]
variable {A : Blocks ι} {x y : ι → ℝ} {a : ℝ}

theorem Nonresonant.no_rotation (h : Nonresonant A)
    (hx : A *ᵥ x = (-a) • y) (hy : A *ᵥ y = a • x) (ha : a ≠ 0) : x = 0 ∧ y = 0 := by
  by_cases hn : x = 0
  · rw [hn,mulVec_zero] at hx
    exact ⟨hn,(smul_eq_zero.mp hx.symm).resolve_left (neg_ne_zero.mpr ha)⟩
  obtain ⟨c,rfl⟩ := h.line hx hy hn
  have he : (a * (c^2 + 1)) • x = 0 := by
    rw [mulVec_smul,hx,smul_smul,smul_smul] at hy
    have e : a * (c^2 + 1) = a - c * (-a) * c := by ring
    rw [e,sub_smul,hy,sub_self]
  exact ((mul_ne_zero ha (by positivity)) ((smul_eq_zero.mp he).resolve_right hn)).elim

theorem Nonresonant.neg (h : Nonresonant A) : Nonresonant (-A) := by
  intro X hx he
  apply h _ hx
  simpa only [action,transpose_neg,neg_mul,mul_neg,← neg_add,neg_eq_zero] using he

end CQL.Saddle
