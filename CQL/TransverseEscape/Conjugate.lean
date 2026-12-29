module

public import CQL.TransverseEscape.Spectral
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Coordinates for the full spectral splitting

December 24, Appendix A, lines 2572–2579 and 2585–2592.
The two invariant subspaces put the derivative into block diagonal form.
The first coordinate is the spectral projection in the chosen basis.
Each block retains its full generalized eigenspaces.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open ExpandingVariation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Matrix in the coordinates of a continuous linear equivalence. -/
def transport (e : E ≃L[ℝ] U) (J : Module.End ℝ E) : U →L[ℝ] U :=
  (e.toContinuousLinearMap.comp (LinearMap.toContinuousLinearMap J)).comp e.symm.toContinuousLinearMap

theorem transport_apply (e : E ≃L[ℝ] U) (J : Module.End ℝ E) (x : U) :
    transport e J x = e (J (e.symm x)) := rfl

variable (J : Module.End ℝ E) (e : plus J ≃L[ℝ] U) (q : nonpositive J ≃L[ℝ] Z)

/-- Product coordinates along the complementary invariant subspaces. -/
def coordinatesFor : E ≃L[ℝ] (U × Z) :=
  ((Submodule.prodEquivOfIsCompl (plus J) (nonpositive J) (complementary J)).symm.toContinuousLinearEquiv).trans
    (e.prodCongr q)

theorem coordinatesFor_fst (x : E) : (coordinatesFor J e q x).1 = e (project J x) := rfl

theorem coordinatesFor_symm (w : U × Z) :
    (coordinatesFor J e q).symm w = (e.symm w.1 : E) + (q.symm w.2 : E) := rfl

theorem diagonalize (w : U × Z) :
    transport (coordinatesFor J e q) J w =
      (transport e (fast J) w.1, transport q (slow J) w.2) := by
  rw [transport_apply, ← ContinuousLinearEquiv.eq_symm_apply, coordinatesFor_symm,
    coordinatesFor_symm, map_add, transport_apply, transport_apply, e.symm_apply_apply,
    q.symm_apply_apply]
  rfl

end CQL.TransverseEscape
