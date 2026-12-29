module

public import CQL.TransverseEscape.LocalGraph
public import CQL.TransverseEscape.Secant

/-!
# Displacement from the graph and transverse differences

December 24, Appendix A, lines 2588–2592.
In the spectral product, retract to the graph along the expanding
direction. Holding the second coordinate fixed avoids differentiating
the graph twice.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {φ : Z → U} {M V : ℝ}

/-- The displacement from the graph, in the positive spectral coordinate. -/
def transverse (φ : Z → U) (w : U × Z) := w.1 - φ w.2

def retract (φ : Z → U) (w : U × Z) := (φ w.2, w.2)

theorem Candidate.transverse_bound (hφ : Candidate φ M V) (hm : 0 ≤ M) :
    Bound (transverse φ) 2 M := by
  let P := ContinuousLinearMap.fst ℝ U Z
  let Q := ContinuousLinearMap.snd ℝ U Z
  have hp : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun x => by
    simp [P, Prod.norm_def]
  have hq : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun x => by
    simp [Q, Prod.norm_def]
  exact ((Bound.linear P hp).sub (hφ.bounds.comp (Bound.linear Q hq) hm)).mono
    (by norm_num) (by simp)

theorem Candidate.derivative (hφ : Candidate φ M V) (w v : U × Z) :
    fderiv ℝ (transverse φ) w v = v.1 - fderiv ℝ φ w.2 v.2 := by
  let P := ContinuousLinearMap.fst ℝ U Z
  let Q := ContinuousLinearMap.snd ℝ U Z
  have h := P.hasFDerivAt.sub ((hφ.bounds.diff (Q w)).hasFDerivAt.comp w Q.hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv v

theorem Candidate.at_zero (hφ : Candidate φ M V) :
    transverse φ 0 = 0 ∧ fderiv ℝ (transverse φ) 0 = ContinuousLinearMap.fst ℝ U Z := by
  refine ⟨?_, ?_⟩
  · change (0:U) - φ 0 = 0
    rw [hφ.zero, sub_zero]
  · apply ContinuousLinearMap.ext
    intro v
    rw [hφ.derivative]
    change v.1 - fderiv ℝ φ 0 v.2 = v.1
    rw [hφ.tangent, zero_apply, sub_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : U × Z → E} {D L : ℝ}

/-- The derivative averaged in the first variable at fixed second coordinate. -/
def across (f : U × Z → E) (φ : Z → U) (w : U × Z) : U →L[ℝ] E :=
  (meanLinear f (w, retract φ w)).comp (ContinuousLinearMap.inl ℝ U Z)

theorem Bound.continuous_across (hf : Bound f D L) (hl : 0 ≤ L) (hφ : Candidate φ M V) :
    Continuous (across f φ) := by
  have hr : Continuous (retract φ) :=
    (hφ.bounds.diff.continuous.comp continuous_snd).prodMk continuous_snd
  exact ((hf.continuous_mean hl).comp (continuous_id.prodMk hr)).clm_comp continuous_const

theorem Bound.across_mul [CompleteSpace E] (hf : Bound f D L) (hl : 0 ≤ L)
    (φ : Z → U) (w : U × Z) :
    across f φ w (transverse φ w) = f w - f (retract φ w) := by
  have h : ContinuousLinearMap.inl ℝ U Z (transverse φ w) = w - retract φ w := by
    ext <;> simp [transverse, retract]
  rw [across, ContinuousLinearMap.comp_apply, h, hf.difference hl]

theorem Candidate.across_zero [CompleteSpace E] (hφ : Candidate φ M V)
    (hd : fderiv ℝ f 0 = 0) : across f φ 0 = 0 := by
  have hr : retract φ 0 = 0 := Prod.ext hφ.zero rfl
  rw [across, hr, meanLinear_same, hd, ContinuousLinearMap.zero_comp]

end CQL.TransverseEscape
