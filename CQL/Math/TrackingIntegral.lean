module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Uniform integral-equation residual on a finite time interval. -/

@[expose] public section
noncomputable section
open Set
open scoped Interval NNReal
namespace CQL

/-- If a continuous path stays within `δ` of the solution starting at its
initial state, its integral-equation residual is at most `(1 + L * b) * δ`
at each time up to `b`. Only values on the two curves enter the estimate. -/
theorem integralResidual_le_of_tracking {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : E → E) (x y : ℝ → E) {K : Set E} {b h δ : ℝ} (hu : h ∈ Icc 0 b)
    (hδ : 0 ≤ δ) (hx : ContinuousOn x (Icc 0 b)) (hxK : MapsTo x (Icc 0 b) K)
    (hyK : MapsTo y (Icc 0 b) K) (h0 : y 0 = x 0)
    (hy : ∀ u ∈ Icc 0 b, HasDerivWithinAt y (F (y u)) (Ici 0) u)
    {L : ℝ≥0} (hL : LipschitzOnWith L F K) (hxy : ∀ u ∈ Icc 0 b, dist (x u) (y u) ≤ δ) :
    ‖x h - x 0 - ∫ u in (0:ℝ)..h, F (x u)‖ ≤ (1+(L:ℝ)*b)*δ := by
  have sub : Icc 0 h ⊆ Icc 0 b := Icc_subset_Icc_right hu.2
  have hxyI : uIcc 0 h = Icc 0 h := uIcc_of_le hu.1
  have hyc : ContinuousOn y (Icc 0 h) :=
    fun u huw => ((hy u (sub huw)).mono Icc_subset_Ici_self).continuousWithinAt
  have iy : IntervalIntegrable (fun u => F (y u)) MeasureTheory.volume 0 h := ((hL.continuousOn.comp hyc (fun _ hv => hyK (sub hv))).mono hxyI.subset).intervalIntegrable
  have ix : IntervalIntegrable (fun u => F (x u)) MeasureTheory.volume 0 h := ((hL.continuousOn.comp (hx.mono sub) (fun _ hv => hxK (sub hv))).mono hxyI.subset).intervalIntegrable
  have ftc : (∫ u in (0:ℝ)..h, F (y u)) = y h-y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hyc
      (fun u huv => (hy u (sub ⟨huv.1.le,huv.2.le⟩)).hasDerivAt (Ici_mem_nhds huv.1)) iy
  have est : ‖∫ u in (0:ℝ)..h, F (y u)-F (x u)‖ ≤ (L:ℝ)*δ*h := by
    have v := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := h)
      (C := (L:ℝ)*δ) (f := fun u => F (y u)-F (x u)) (by
        intro u huv
        have h' := sub ⟨(uIoc_of_le hu.1 ▸ huv).1.le,(uIoc_of_le hu.1 ▸ huv).2⟩
        have e := hL.dist_le_mul _ (hyK h') _ (hxK h')
        rw [dist_eq_norm] at e
        exact e.trans (mul_le_mul_of_nonneg_left (by simpa only [dist_comm (x u) (y u)] using hxy u h' : dist (y u) (x u) ≤ δ) L.property))
    simpa [Real.norm_eq_abs,abs_of_nonneg hu.1] using v
  calc
    _ = ‖(x h-y h)+(∫ u in (0:ℝ)..h, F (y u)-F (x u))‖ := by
      rw [intervalIntegral.integral_sub iy ix, ftc, h0]
      congr 1
      abel
    _ ≤ ‖x h-y h‖+‖∫ u in (0:ℝ)..h, F (y u)-F (x u)‖ := norm_add_le _ _
    _ ≤ δ+(L:ℝ)*δ*h := add_le_add (by simpa only [dist_eq_norm] using hxy h hu) est
    _ ≤ δ+(L:ℝ)*δ*b := add_le_add le_rfl (mul_le_mul_of_nonneg_left hu.2 (mul_nonneg L.property hδ))
    _ = (1+(L:ℝ)*b)*δ := by ring

end CQL
