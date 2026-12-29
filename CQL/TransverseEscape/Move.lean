module

public import CQL.TransverseEscape.Flat

/-!
# The transverse coordinate in the original space

December 24, Appendix A, lines 2589–2592 and 2601–2604.
Compose the displacement from the graph with the affine change of
coordinates. The derivative at the equilibrium is exactly the first
linear projection. The global bounds include the norm of the change of
coordinates.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Z → U} {M V : ℝ} {p : E} {T : E ≃L[ℝ] (U × Z)}

def shift (p : E) (T : E ≃L[ℝ] (U × Z)) (x : E) := T (x - p)

theorem shift_diff (x : E) : HasFDerivAt (shift p T) T.toContinuousLinearMap x :=
  T.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)

theorem shift_zero : shift p T p = 0 := by simp [shift]

theorem shift_bound : Bound (shift p T) ‖T.toContinuousLinearMap‖ 0 := by
  refine ⟨fun x => (shift_diff x).differentiableAt, fun x => ?_, fun x y => ?_⟩
  · rw [(shift_diff _).fderiv]
  rw [(shift_diff _).fderiv, (shift_diff _).fderiv, sub_self, norm_zero, zero_mul]

def coordinate (p : E) (T : E ≃L[ℝ] (U × Z)) (φ : Z → U) : E → U :=
  transverse φ ∘ shift p T

theorem Candidate.coordinate_bound (hφ : Candidate φ M V) (hm : 0 ≤ M) :
    Bound (coordinate p T φ) (2*‖T.toContinuousLinearMap‖)
      (M*‖T.toContinuousLinearMap‖*‖T.toContinuousLinearMap‖) := by
  simpa only [coordinate, mul_zero, add_zero] using
    (hφ.transverse_bound hm).comp (shift_bound (p := p) (T := T)) hm

theorem Candidate.coordinate_derivative (hφ : Candidate φ M V) (hm : 0 ≤ M) (x v : E) :
    fderiv ℝ (coordinate p T φ) x v =
      fderiv ℝ (transverse φ) (shift p T x) (T v) := by
  have h := ((hφ.transverse_bound hm).diff (shift p T x)).hasFDerivAt.comp x (shift_diff x)
  exact DFunLike.congr_fun h.fderiv v

theorem Candidate.coordinate_at (hφ : Candidate φ M V) (hm : 0 ≤ M) :
    coordinate p T φ p = 0 ∧ ∀ x, fderiv ℝ (coordinate p T φ) p x = (T x).1 := by
  refine ⟨?_, fun x => ?_⟩
  · rw [coordinate, Function.comp_apply, shift_zero, hφ.at_zero.1]
  rw [hφ.coordinate_derivative hm, shift_zero, hφ.at_zero.2]
  rfl

end CQL.TransverseEscape
