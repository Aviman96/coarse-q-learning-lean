module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous generic separation of affine functions of individual
coordinates. Only equal slopes are restricted. -/
@[expose] public section
noncomputable section
namespace CQL
open MeasureTheory Set

variable {S : Type*} [Fintype S]

private def coordinateTie (i j : S) (a b c : ℝ) : AffineSubspace ℝ (S → ℝ) where
  carrier := {x | a + c * x i = b + c * x j}
  smul_vsub_vadd_mem' t x y z hx hy hz := by
    simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul] at *
    linarith only [congrArg (fun r : ℝ => t * r) hx,congrArg (fun r : ℝ => t * r) hy,hz]

omit [Fintype S] in
private theorem coordinateTie_proper {i j : S} (ne : i ≠ j) (a b : ℝ) {c : ℝ} (pos : 0 < c) :
    coordinateTie i j a b c ≠ ⊤ := by
  classical
  intro he
  let v : S → ℝ := fun s => if s = i then 1 else 0
  have all (x : S → ℝ) : x ∈ coordinateTie i j a b c := by rw [he]; exact AffineSubspace.mem_top _ _ _
  have zero := all 0
  have spike := all v
  change a + c * (0 : S → ℝ) i = b + c * (0 : S → ℝ) j at zero
  change a + c * v i = b + c * v j at spike
  simp only [v,ne.symm,ite_true,ite_false,Pi.zero_apply,mul_one,mul_zero,add_zero] at zero spike
  linarith

variable {A : Type*} [Finite A] (b c : A → S → ℝ)

/-- No two parallel lines for one index have the same intercept after
independent coordinate perturbations. -/
def separatedCoordinates : Set (S → ℝ) :=
  {x | ∀ a i j, i ≠ j → c a i = c a j → b a i + c a i * x i ≠ b a j + c a j * x j}

theorem separatedCoordinates_generic (pos : ∀ a i, 0 < c a i) :
    IsOpen (separatedCoordinates b c) ∧ Dense (separatedCoordinates b c) ∧
    ∀ᵐ x ∂volume, x ∈ separatedCoordinates b c := by
  have full : ∀ᵐ x ∂volume, x ∈ separatedCoordinates b c := by
    simp only [separatedCoordinates,mem_ofPred_eq,ae_all_iff]
    intro a i j ne eq
    rw [ae_iff]
    simp only [not_not,eq]
    exact Measure.addHaar_affineSubspace volume (coordinateTie i j (b a i) (b a j) (c a j))
      (coordinateTie_proper ne _ _ (pos a j))
  refine ⟨?_,Measure.dense_of_ae full,full⟩
  unfold separatedCoordinates
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun a => ?_
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases ne : i = j
  · simp [ne]
  by_cases he : c a i = c a j
  · simp only [ne,he,ne_eq,not_false_eq_true,true_implies]
    exact isOpen_ne_fun (continuous_const.add (continuous_const.mul (continuous_apply i)))
      (continuous_const.add (continuous_const.mul (continuous_apply j)))
  · simp [he]

end CQL
