module

public import CQL.Folds.Cramer
public import CQL.Saddle.Spectrum

/-!
# Differential conditions for a saddle-node

The last coordinate is the scalar parameter. The expression
D²F[(a,0),(a,0)] below is a repeated Fréchet derivative, evaluated
twice on a horizontal vector. The field may be defined by an arbitrary
extension away from a neighborhood of the point in question.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open Filter Function
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → E} {p : E × ℝ} {a : E} {x : ℝ → E × ℝ} {L : E →L[ℝ] ℝ}

def horizontal (F : E × ℝ → E) (p : E × ℝ) : Module.End ℝ E :=
  (fderiv ℝ F p).toLinearMap.comp (LinearMap.inl ℝ E ℝ)

def parameter (F : E × ℝ → E) (p : E × ℝ) : E :=
  fderiv ℝ F p (0,1)

def quadratic (F : E × ℝ → E) (p : E × ℝ) (a : E) : E :=
  fderiv ℝ (fderiv ℝ F) p (a,0) (a,0)

/-- The right and left eigenvectors and the two scalar tests. -/
structure Tests (F : E × ℝ → E) (p : E × ℝ) (a : E) (L : E →L[ℝ] ℝ) : Prop where
  right : horizontal F p a = 0
  right_ne : a ≠ 0
  left : ∀ b, L (horizontal F p b) = 0
  left_ne : L ≠ 0
  transverse : L (parameter F p) ≠ 0
  curvature : L (quadratic F p a) ≠ 0

/-- Smooth family, equilibrium, exact spectral condition and both
nondegeneracy tests. The nullvector is normalized by the local curve. -/
structure SaddleNode [FiniteDimensional ℝ E] (F : E × ℝ → E) (p : E × ℝ) : Prop where
  smooth : ContDiffAt ℝ ∞ F p
  zero : F p = 0
  center : SimpleCenter (complexCharacteristicRoots (horizontal F p))
  tests : ∃ a L, Tests F p a L

theorem horizontal_eq (h : DifferentiableAt ℝ F p) :
    horizontal F p = (fderiv ℝ (fun y => F (y,p.2)) p.1).toLinearMap := by
  have hh := h.hasFDerivAt.comp (f := fun y => (y,p.2)) p.1
    (hasFDerivAt_prodMk_left p.1 p.2)
  rw [show fderiv ℝ (fun y => F (y,p.2)) p.1 = _ from hh.fderiv]
  rfl

theorem split_derivative (F : E × ℝ → E) (p v : E × ℝ) :
    fderiv ℝ F p v = horizontal F p v.1 + v.2 • parameter F p := by
  change _ = fderiv ℝ F p (v.1,0) + v.2 • fderiv ℝ F p (0,1)
  rw [← map_smul,← map_add]
  simp

end CQL.Saddle
