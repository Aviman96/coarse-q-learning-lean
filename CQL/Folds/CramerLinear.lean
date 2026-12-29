module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Basic.Real.Basic

/-!
# A block form of Cramer's rule

For the local determinant coordinate in December B.1, lines 2993–3003.
The last column is replaced by a solution vector, so the sign in the
determinant identity is positive.
-/

@[expose] public section
noncomputable section

namespace CQL.Folds

open Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

private theorem det_upper (M : E × ℝ →ₗ[ℝ] E × ℝ) (A : E →ₗ[ℝ] E)
    (h : ∀ v, M (v, 0) = (A v, 0)) :
    LinearMap.det M = LinearMap.det A * (M (0, 1)).2 := by
  let b := finBasis ℝ E
  let c := Basis.singleton Unit ℝ
  let B := (LinearMap.fst ℝ E ℝ).comp (M.comp (LinearMap.inr ℝ E ℝ))
  let D := (LinearMap.snd ℝ E ℝ).comp (M.comp (LinearMap.inr ℝ E ℝ))
  have hm : LinearMap.toMatrix (b.prod c) (b.prod c) M =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) (LinearMap.toMatrix c b B)
        0 (LinearMap.toMatrix c c D) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, B, D, h]
  rw [← LinearMap.det_toMatrix (b.prod c), hm, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_ring]
  rfl

private theorem det_lower (M : E × ℝ →ₗ[ℝ] E × ℝ) (A : E →ₗ[ℝ] E)
    (ha : ∀ v, (M (v, 0)).1 = A v) (h : ∀ s, M (0, s) = (0, s)) :
    LinearMap.det M = LinearMap.det A := by
  let b := finBasis ℝ E
  let c := Basis.singleton Unit ℝ
  let C := (LinearMap.snd ℝ E ℝ).comp (M.comp (LinearMap.inl ℝ E ℝ))
  have hm : LinearMap.toMatrix (b.prod c) (b.prod c) M =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0 (LinearMap.toMatrix b c C)
        (LinearMap.toMatrix c c LinearMap.id) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, C, ha, h]
  rw [← LinearMap.det_toMatrix (b.prod c), hm, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_id, mul_one]

/-- If L sends w to the last unit vector, its determinant times the last
coordinate of w equals the determinant of its state block A. Neither block
nor full map is required to be invertible. -/
theorem det_mul_snd (L : E × ℝ →ₗ[ℝ] E × ℝ) (A : E →ₗ[ℝ] E) (w : E × ℝ)
    (ha : ∀ v, (L (v, 0)).1 = A v) (hw : L w = (0, 1)) :
    LinearMap.det L * w.2 = LinearMap.det A := by
  let M := (LinearMap.inl ℝ E ℝ).coprod (LinearMap.toSpanSingleton ℝ (E × ℝ) w)
  have hM (v : E) (s : ℝ) : M (v, s) = (v, 0) + s • w := rfl
  have hm : LinearMap.det M = w.2 := by
    rw [det_upper M LinearMap.id (by intro v; simp [hM]), LinearMap.det_id, one_mul]
    simp [hM]
  rw [← hm, ← LinearMap.det_comp]
  apply det_lower
  · intro v
    simpa [hM] using ha v
  · intro s
    rw [LinearMap.comp_apply, hM, show ((0, 0) : E × ℝ) = 0 from rfl, zero_add, map_smul, hw]
    simp [Prod.smul_mk]

end CQL.Folds
