module

public import CQL.Dynamics.LocalSpectrum

/-!
# Ambient hyperbolicity of the joint equation

The valuation dynamics on the full positive frequency orthant has
one additional transverse direction of eigenvalue −1 compared with the
simplex tangent. We use the ambient derivative for isolation only.
All dimension comparisons continue to refer to the simplex tangent.
-/

@[expose] public section
noncomputable section
namespace CQL.Isolation
open Polynomial
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

theorem ambient_charpoly (hv : IsSVE T β v) :
    (fderiv ℝ (jointDrift T β) (v, propensity T β v)).toLinearMap.charpoly =
      (normalizedJacobian T β v).charpoly * (X + 1) ^ Fintype.card S := by
  classical
  let L := (fderiv ℝ (jointDrift T β) (v, propensity T β v)).toLinearMap
  let A := normalizedJacobian T β v
  let B := (fderiv ℝ (propensity T β) v).toLinearMap
  let b := Module.finBasis ℝ (Valuation S)
  let C : Module.End ℝ (Valuation S) := -LinearMap.id
  have he (k) : L k = (A k.1, B k.1 - k.2) := fderiv_jointDrift_at_equilibrium T β v hv k
  have hb : LinearMap.toMatrix (b.prod b) (b.prod b) L =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0 (LinearMap.toMatrix b b B)
        (LinearMap.toMatrix b b C) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, he, C]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have hc : LinearMap.toMatrix b b C = Matrix.diagonal (fun _ => (-1 : ℝ)) := by
    ext i j
    by_cases hij : i = j <;> simp [C, LinearMap.toMatrix_apply, hij]
  rw [← LinearMap.charpoly_toMatrix L (b.prod b), hb, Matrix.charpoly_fromBlocks_zero₁₂,
    LinearMap.charpoly_toMatrix, hc, Matrix.charpoly_diagonal]
  simp [Valuation, A]

theorem ambient_hyperbolic (hv : IsSVE T β v)
    (hh : HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v))) :
    HyperbolicSpectrum (complexCharacteristicRoots
      (fderiv ℝ (jointDrift T β) (v, propensity T β v)).toLinearMap) := by
  have hx : (X + 1 : Polynomial ℝ) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ℝ)
  have hr : (X + 1 : Polynomial ℝ).aroots ℂ = {-1} := by
    rw [aroots_def, Polynomial.map_add, map_X, Polynomial.map_one, ← C_1, roots_X_add_C]
  rw [complexCharacteristicRoots, ambient_charpoly hv, aroots_mul
    (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (pow_ne_zero _ hx)), aroots_pow, hr,
    Multiset.nsmul_singleton]
  intro z hz
  rcases Multiset.mem_add.mp hz with h | h
  · exact hh _ h
  rw [Multiset.eq_of_mem_replicate h]
  norm_num

end CQL.Isolation
