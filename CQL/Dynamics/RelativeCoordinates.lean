module

public import CQL.Dynamics.LocalSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The relative valuation coordinates

Any reference class can be used. The projection forgets exactly the
common shifts. The induced map has all remaining characteristic roots
with their algebraic multiplicities.
-/

@[expose] public section
noncomputable section
namespace CQL.ThreeClass
open Polynomial

variable {S : Type*} [DecidableEq S]

abbrev Other (a : S) := {i : S // i ≠ a}

theorem other_card [Fintype S] (a : S) : Fintype.card (Other a) = Fintype.card S - 1 := by
  simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun i : S => i = a)

def differences (a : S) : Valuation S →ₗ[ℝ] Valuation (Other a) where
  toFun v i := v i - v a
  map_add' v w := by ext i; simp only [Pi.add_apply]; abel
  map_smul' c v := by ext i; simp [mul_sub]

def representative (a : S) : Valuation (Other a) →ₗ[ℝ] Valuation S where
  toFun v i := if h : i ≠ a then v ⟨i, h⟩ else 0
  map_add' v w := by ext i; by_cases h : i = a <;> simp [h]
  map_smul' c v := by ext i; by_cases h : i = a <;> simp [h]

theorem differences_repr (a : S) (v : Valuation (Other a)) :
    differences a (representative a v) = v := by
  ext i
  simp [differences, representative, i.property]

theorem repr_differences (a : S) (v : Valuation S) :
    representative a (differences a v) = v - v a • (1 : Valuation S) := by
  ext i
  by_cases h : i = a <;> simp [representative, differences, h]

theorem differences_eq_iff (a : S) (v w : Valuation S) :
    differences a v = differences a w ↔ ∃ c : ℝ, v = w + c • (1 : Valuation S) := by
  constructor
  · intro e
    have h := congrArg (representative a) e
    rw [repr_differences, repr_differences] at h
    exact ⟨v a - w a, by rw [sub_smul]; exact (sub_eq_iff_eq_add.mp h).trans (by abel)⟩
  · rintro ⟨c, rfl⟩
    ext i
    simp [differences]

def relative (a : S) (A : Module.End ℝ (Valuation S)) :
    Module.End ℝ (Valuation (Other a)) :=
  (differences a).comp (A.comp (representative a)) - 1

theorem relative_apply (a : S) (A : Module.End ℝ (Valuation S)) (h : A 1 = 0)
    (v : Valuation S) : relative a A (differences a v) = differences a ((A - 1) v) := by
  change differences a (A (representative a (differences a v))) - differences a v =
    differences a (A v - v)
  rw [repr_differences, map_sub, map_smul, h, smul_zero, sub_zero, map_sub]

private theorem shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (L : Module.End ℝ E) :
    (L - 1).charpoly = L.charpoly.comp (X + 1) := by
  simpa only [one_smul, map_one] using LinearMap.charpoly_sub_smul L 1

theorem relative_polynomial [Fintype S] (a : S) (A : Module.End ℝ (Valuation S)) (h : A 1 = 0) :
    (A - 1).charpoly = (relative a A).charpoly * (X + 1) := by
  let D := A.comp (representative a)
  have he : A = D.comp (differences a) := by
    apply LinearMap.ext
    intro v
    change A v = A (representative a (differences a v))
    rw [repr_differences, map_sub, map_smul, h, smul_zero, sub_zero]
  let e := Pi.basisFun ℝ S
  let f := Pi.basisFun ℝ (Other a)
  have hn : Fintype.card (Other a) ≤ Fintype.card S := by rw [other_card]; omega
  have hp : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨a⟩
  have ho : Fintype.card S - Fintype.card (Other a) = 1 := by rw [other_card]; omega
  have hc : A.charpoly = X * ((differences a).comp D).charpoly := by
    conv_lhs => rw [he]
    rw [← LinearMap.charpoly_toMatrix _ e, ← LinearMap.charpoly_toMatrix _ f,
      LinearMap.toMatrix_comp e f e, LinearMap.toMatrix_comp f e f,
      Matrix.charpoly_mul_comm_of_le _ _ hn, ho, pow_one]
  rw [shift, relative, shift, hc, mul_comp, X_comp, mul_comm]

end CQL.ThreeClass
