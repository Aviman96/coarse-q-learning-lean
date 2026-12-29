module

public import CQL.TransverseEscape.Factor
public import CQL.TransverseEscape.Conjugate

/-!
# The nonlinear remainder in centered coordinates

December 24, Appendix A, lines 2585–2592.
Translate to the equilibrium, change linear coordinates and remove the
full derivative. Both coordinate projections then satisfy the hypotheses
of the cutoff construction.
-/

@[expose] public section
noncomputable section

namespace CQL.TransverseEscape

open Set Filter
open scoped Topology

variable {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In coordinates centered at p, subtract the full derivative including its nilpotent part. -/
def nonlinear (e : E ≃L[ℝ] U) (p : E) (F : E → E) (x : U) : U :=
  e (F (p + e.symm x)) - transport e (fderiv ℝ F p).toLinearMap x

theorem nonlinear_flat (e : E ≃L[ℝ] U) {p : E} {F : E → E}
    (hf : ContDiffAt ℝ 2 F p) (h0 : F p = 0) : Flat (nonlinear e p F) := by
  let T := transport e (fderiv ℝ F p).toLinearMap
  let k := fun x : U => p + e.symm x
  have he : k 0 = p := by simp [k]
  have hk : HasFDerivAt k e.symm.toContinuousLinearMap 0 :=
    e.symm.hasFDerivAt.const_add p
  have hf' : ContDiffAt ℝ 2 F (k 0) := by rw [he]; exact hf
  have hd := (hf'.differentiableAt (by norm_num)).hasFDerivAt
  have hd' := e.hasFDerivAt.comp 0 (hd.comp 0 hk)
  change HasFDerivAt (e ∘ F ∘ k) _ (0:U) at hd'
  rw [he] at hd'
  have hj : HasFDerivAt (e ∘ F ∘ k) T (0:U) := hd'
  have hc : ContDiff ℝ 2 k := contDiff_const.add e.symm.contDiff
  refine ⟨?_, ?_, ?_⟩
  · exact (e.contDiff.contDiffAt.comp 0 (hf'.comp 0 hc.contDiffAt)).sub
      T.contDiff.contDiffAt
  · simp [nonlinear, h0]
  · exact (hj.sub T.hasFDerivAt).fderiv.trans (sub_self T)

theorem Flat.after {f : U → Z} (hf : Flat f) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : Z →L[ℝ] V) : Flat (L ∘ f) := by
  refine ⟨L.contDiff.contDiffAt.comp 0 hf.smooth, by simp [hf.zero], ?_⟩
  rw [fderiv_comp _ (L.differentiableAt) (hf.smooth.differentiableAt
    (by norm_num)), L.fderiv, hf.linear, ContinuousLinearMap.comp_zero]

end CQL.TransverseEscape
