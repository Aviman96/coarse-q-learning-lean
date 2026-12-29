module

public import CQL.Dynamics.LocalCorrespondence
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Algebraic multiplicities on the joint simplex tangent

Appendix A, Proposition A.7, lines 408–432 (PDF pp. 51–52). A product basis
of the valuation space and the zero-sum frequency tangent gives a lower
triangular block matrix. Its characteristic roots over the complex numbers
count algebraic multiplicities, including repeated normalized roots at −1.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace CQL

variable {S : Type*} [Fintype S] [DecidableEq S]
variable (T : ReducedTree S) (β : Sensitivity) (v : Valuation S)

theorem jointTangentJacobian_charpoly :
    (jointTangentJacobian T β v).charpoly =
      (normalizedJacobian T β v).charpoly * (X + 1) ^ (Fintype.card S - 1) := by
  classical
  let A := normalizedJacobian T β v
  let B := propensityTangentDerivative T β v
  let b := Module.finBasis ℝ (Valuation S)
  let c := Module.finBasis ℝ (frequencyTangent S)
  let C : Module.End ℝ (frequencyTangent S) := -LinearMap.id
  have hb : LinearMap.toMatrix (b.prod c) (b.prod c) (jointTangentJacobian T β v) =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0 (LinearMap.toMatrix b c B)
        (LinearMap.toMatrix c c C) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, jointTangentJacobian, A, B, C]
  have hc : LinearMap.toMatrix c c C = Matrix.diagonal (fun _ => (-1 : ℝ)) := by
    ext i j
    by_cases he : i = j <;> simp [C, LinearMap.toMatrix_apply, he]
  have := T.support.nonempty_class
  rw [← LinearMap.charpoly_toMatrix _ (b.prod c), hb, Matrix.charpoly_fromBlocks_zero₁₂,
    LinearMap.charpoly_toMatrix, hc, Matrix.charpoly_diagonal]
  simp [finrank_frequencyTangent, A]

/-- All complex characteristic roots of a real endomorphism with algebraic multiplicity. -/
def complexCharacteristicRoots {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L : Module.End ℝ E) : Multiset ℂ := L.charpoly.aroots ℂ

theorem jointTangentJacobian_complexRoots :
    complexCharacteristicRoots (jointTangentJacobian T β v) =
      complexCharacteristicRoots (normalizedJacobian T β v) +
        Multiset.replicate (Fintype.card S - 1) (-1) := by
  have hx : (X + 1 : Polynomial ℝ) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ℝ)
  have hr : (X + 1 : Polynomial ℝ).aroots ℂ = {-1} := by
    rw [aroots_def, Polynomial.map_add, map_X, Polynomial.map_one, ← C_1, roots_X_add_C]
  rw [complexCharacteristicRoots, jointTangentJacobian_charpoly, aroots_mul
    (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (pow_ne_zero _ hx)), aroots_pow, hr,
    Multiset.nsmul_singleton]
  rfl

/-- Hyperbolicity excludes every complex characteristic root on the imaginary axis. -/
def HyperbolicSpectrum (roots : Multiset ℂ) : Prop := ∀ z ∈ roots, z.re ≠ 0

/-- Unstable directions counted over the complex roots with positive real part. -/
def unstableRootCount (roots : Multiset ℂ) : ℕ := (roots.filter (fun z => 0 < z.re)).card

theorem jointTangentJacobian_hyperbolicity_and_unstable_count :
    (HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)) ↔
      HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian T β v))) ∧
    unstableRootCount (complexCharacteristicRoots (normalizedJacobian T β v)) =
      unstableRootCount (complexCharacteristicRoots (jointTangentJacobian T β v)) := by
  rw [jointTangentJacobian_complexRoots]
  constructor
  · constructor
    · intro ha z hz
      obtain h | h := Multiset.mem_add.mp hz
      · exact ha z h
      · rw [Multiset.eq_of_mem_replicate h]
        norm_num
    · exact fun h z hz => h z (Multiset.mem_add.mpr (Or.inl hz))
  · have h : (Multiset.replicate (Fintype.card S - 1) (-1 : ℂ)).filter (fun z => 0 < z.re) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro z hz
      rw [Multiset.eq_of_mem_replicate hz]
      norm_num
    simp [unstableRootCount, Multiset.filter_add, h]

/-- A tangent endomorphism agreeing with the actual derivative at an equilibrium
has exactly the above spectrum, independent of its presentation. -/
theorem eq_jointTangentJacobian_of_fderiv (hv : IsSVE T β v)
    (J : Module.End ℝ (Valuation S × frequencyTangent S))
    (hJ : ∀ h, jointTangentInclusion (J h) =
      fderiv ℝ (jointDrift T β) (v, propensity T β v) (jointTangentInclusion h)) :
    J = jointTangentJacobian T β v := by
  apply LinearMap.ext
  intro h
  exact isometry_jointTangentInclusion.injective
    ((hJ h).trans (jointTangentJacobian_eq_fderiv T β v hv h).symm)

end CQL
