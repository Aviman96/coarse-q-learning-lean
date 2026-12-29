module

public import CQL.Quotient.Coordinates
public import CQL.Dynamics.LocalSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The spectrum of the normalized quotient

December 24, E.5, pp. 101–102, lines 5713–5715 and 5726–5747. The
identity for reversed products works also at singular derivatives, so
the comparison needs no sign restriction on either payoff difference.
-/

@[expose] public section

noncomputable section

open Polynomial Module
namespace CQL.Cycling.Robust

private theorem shifted (L : Module.End ℝ (ℝ × ℝ)) :
    (L - 1).charpoly = L.charpoly.comp (X + 1) := by
  simpa only [one_smul, map_one] using LinearMap.charpoly_sub_smul L 1

private theorem reversed_pair (A B : Module.End ℝ (ℝ × ℝ)) :
    (A.comp B - 1).charpoly = (B.comp A - 1).charpoly := by
  let e := Basis.finTwoProd ℝ
  rw [shifted, shifted, ← LinearMap.charpoly_toMatrix _ e,
    ← LinearMap.charpoly_toMatrix (B.comp A) e, LinearMap.toMatrix_comp e e e,
    LinearMap.toMatrix_comp e e e, Matrix.charpoly_mul_comm]

namespace Θ

variable (θ : Θ) {β : Sensitivity} {V : Valuation Classes}

/-- The two Fréchet derivatives reverse the differential factors of
K and the binary probabilities, then each subtracts the identity. -/
theorem gap_derivatives (hV : IsSVE θ.tree β V) :
    let D := fderiv ℝ θ.targetGaps (shares β V)
    let Q := fderiv ℝ (gapChoices β) (gaps V)
    fderiv ℝ (θ.gapField β) (gaps V) = D.comp Q - ContinuousLinearMap.id ℝ _ ∧
    fderiv ℝ (θ.field β) (shares β V) = Q.comp D - ContinuousLinearMap.id ℝ _ := by
  let D := fderiv ℝ θ.targetGaps (shares β V)
  let Q := fderiv ℝ (gapChoices β) (gaps V)
  have hd : HasFDerivAt θ.targetGaps D (shares β V) :=
    (θ.analyticAt_targetGaps (shares_mem β V)).differentiableAt.hasFDerivAt
  have hq : HasFDerivAt (gapChoices β) Q (gaps V) :=
    (analyticAt_gapChoices β (gaps V)).differentiableAt.hasFDerivAt
  have hd' : HasFDerivAt θ.targetGaps D (gapChoices β (gaps V)) := by
    rw [gapChoices_gaps]
    exact hd
  have hq' : HasFDerivAt (gapChoices β) Q (θ.targetGaps (shares β V)) := by
    rw [θ.targetGaps_eq, ← (θ.sve_iff β V).mp hV]
    exact hq
  constructor
  · exact ((hd'.comp _ hq).sub (hasFDerivAt_id _)).fderiv
  · rw [funext (θ.field_eq_gapChoices β)]
    exact ((hq'.comp _ hd).sub (hasFDerivAt_id _)).fderiv

theorem gap_charpoly (hV : IsSVE θ.tree β V) :
    (fderiv ℝ (θ.gapField β) (gaps V)).toLinearMap.charpoly =
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap.charpoly := by
  obtain ⟨hg,hp⟩ := θ.gap_derivatives hV
  rw [hg,hp]
  exact reversed_pair (fderiv ℝ θ.targetGaps (shares β V)).toLinearMap
    (fderiv ℝ (gapChoices β) (gaps V)).toLinearMap

theorem gap_roots (hV : IsSVE θ.tree β V) :
    complexCharacteristicRoots (fderiv ℝ (θ.gapField β) (gaps V)).toLinearMap =
      complexCharacteristicRoots (fderiv ℝ (θ.field β) (shares β V)).toLinearMap := by
  rw [complexCharacteristicRoots, θ.gap_charpoly hV]
  rfl

/-- Source transfer in E.5. The hypothesis only concerns the reduced
joint plane, with neither a nonreal pair nor a fixed expansion margin. -/
theorem quotient_source (hV : IsSVE θ.tree β V)
    (hu : ∀ W, IsSVE θ.tree β W → W = V)
    (hs : ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.field β) (shares β V)).toLinearMap, 0 < z.re) :
    (∀ g, θ.gapField β g = 0 ↔ g = gaps V) ∧
    ∀ z ∈ complexCharacteristicRoots
      (fderiv ℝ (θ.gapField β) (gaps V)).toLinearMap, 0 < z.re := by
  refine ⟨θ.unique_gap_zero hV hu, ?_⟩
  rw [θ.gap_roots hV]
  exact hs

end Θ
end CQL.Cycling.Robust
