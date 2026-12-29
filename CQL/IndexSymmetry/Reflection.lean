module

public import CQL.IndexSymmetry.Cancellation
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! # Reversing exactly three coordinates in the ambient space -/

@[expose] public section
noncomputable section
namespace CQL.IndexSymmetry
open CQL.Orientation
open scoped ContDiff
variable {J : Type*}

abbrev Labels (J : Type*) := Fin 3 ⊕ J

def weight : Labels J → ℝ := Sum.elim (fun _ => -1) (fun _ => 1)

def reflection : Space (Labels J) →L[ℝ] Space (Labels J) :=
  ContinuousLinearMap.pi fun i => weight i • ContinuousLinearMap.proj i

@[simp] theorem apply_reflection (x : Space (Labels J)) (i : Labels J) :
    reflection x i = weight i * x i := rfl

theorem involution : Function.Involutive (reflection (J := J)) := by
  intro x
  ext i
  cases i <;> simp [weight]

def reflect : Space (Labels J) ≃ Space (Labels J) :=
  ⟨reflection,reflection,involution,involution⟩

variable [Fintype J]

theorem distance_le (x p : Space (Labels J)) (hp : ∀ i, p (.inl i) = 0) :
    dist (reflection x) p ≤ dist x p := by
  rw [dist_eq_norm,dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  refine le_trans ?_ (norm_le_pi_norm (x-p) i)
  cases i <;> simp [weight,hp]

theorem determinant (x : Space (Labels J)) : jac reflection x = -1 := by
  classical
  have he : LinearMap.toMatrix' (reflection (J := J)).toLinearMap = Matrix.diagonal weight := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change weight i * ((Pi.single j 1 : Space (Labels J)) i) = _
    by_cases h : i = j
    · subst j
      simp
    · rw [Pi.single_eq_of_ne h,mul_zero,Matrix.diagonal_apply_ne _ h]
  unfold jac
  rw [reflection.hasFDerivAt.fderiv]
  change LinearMap.det (reflection (J := J)).toLinearMap = _
  rw [← LinearMap.det_toMatrix',he,Matrix.det_diagonal,Fintype.prod_sum_type]
  norm_num [weight]

def reverseThree (p : Space (Labels J)) (hp : ∀ i, p (.inl i) = 0) : Reversal p where
  map := reflect
  smooth := (reflection (J := J)).contDiff
  distance := by
    intro x
    refine le_antisymm (distance_le x p hp) ?_
    have he := distance_le (reflection x) p hp
    rw [involution x] at he
    exact he
  determinant := determinant

end CQL.IndexSymmetry
