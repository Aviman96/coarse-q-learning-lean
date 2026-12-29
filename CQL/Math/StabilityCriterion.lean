module

public import CQL.Math.GrowingModes

/-!
# The local stability criterion for hyperbolic equilibria

December A.7, X06. The vector field is C¹ on the given open set. The
conclusions quantify over every nearby start and every forward solution.
-/

@[expose] public section
noncomputable section
namespace CQL.LinearStability
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem criterion (U : Set E) (F : E → E) (p : E) (hu : IsOpen U) (hp : p ∈ U)
    (hf : ContDiffOn ℝ 1 F U) (h0 : F p = 0)
    (hs : ∀ z ∈ (fderiv ℝ F p).toLinearMap.charpoly.aroots ℂ, z.re ≠ 0) :
    let roots := (fderiv ℝ F p).toLinearMap.charpoly.aroots ℂ
    (LocallyAsymptoticallyStable U (Solution U F) p ↔ ∀ z ∈ roots, z.re < 0) ∧
    (LocallyExponentiallyStable U (Solution U F) p ↔ ∀ z ∈ roots, z.re < 0) := by
  have neg (h : LyapunovStable U (Solution U F) p) :
      ∀ z ∈ (fderiv ℝ F p).toLinearMap.charpoly.aroots ℂ, z.re < 0 := by
    intro z hz
    rcases lt_or_gt_of_ne (hs z hz) with hneg | hpos
    · exact hneg
    · exact False.elim (unstable hu hp hf h0 hs hz hpos h)
  exact ⟨⟨fun h => neg h.1,fun h => (exponential hu hp hf h0 h).locallyAsymptoticallyStable⟩,
    ⟨fun h => neg h.lyapunovStable,exponential hu hp hf h0⟩⟩

end CQL.LinearStability
