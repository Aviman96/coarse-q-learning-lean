module

public import CQL.ExponentialLearning.Posterior
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Normalizing a conjugate density after a change of coordinates

December 24, §5.1, footnote 41. This lemma includes the Jacobian of the map
from the natural parameter to the parameter of a named distribution.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal

namespace CQL.ExponentialLearning

/-- Identification by a normalized probability density, over any carrier. -/
theorem normalized_tilt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (hp : IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (c * exp (f x)))) :
    Integrable (fun x ↦ exp (f x)) μ ∧ (∫ x, exp (f x) ∂μ) = c⁻¹ ∧
      μ.tilted f = μ.withDensity (fun x ↦ ENNReal.ofReal (c * exp (f x))) := by
  have hm := hp.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
  have hint : (∫ x, c * exp (f x) ∂μ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦
      mul_nonneg hc.le (exp_pos _).le) (measurable_const.mul hf.exp).aestronglyMeasurable,
      hm, ENNReal.toReal_one]
  rw [integral_const_mul] at hint
  have hi : Integrable (fun x ↦ exp (f x)) μ := by
    by_contra h
    rw [integral_undef h, mul_zero] at hint
    exact zero_ne_one hint
  have hnorm := (inv_eq_of_mul_eq_one_right hint).symm
  refine ⟨hi, hnorm, ?_⟩
  simp only [Measure.tilted, hnorm, div_inv_eq_mul, mul_comm c]

/-- Pull a probability density back by a smooth injective coordinate on the full line.
The image need only carry the target law up to null sets. -/
theorem Family.dy_map {Ω : Type*} [MeasurableSpace Ω] (F : Family Ω)
    (hD : F.domain = univ) (w z : ℝ) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hinj : Function.Injective φ)
    (hr : MeasurableSet (range φ)) {p : ℝ → ℝ≥0∞}
    (hp : IsProbabilityMeasure (volume.withDensity p))
    (hs : ∀ᵐ y ∂volume, y ∉ range φ → p y = 0)
    {c : ℝ} (hc : 0 < c)
    (hj : ∀ t, ENNReal.ofReal |φ' t| * p (φ t) = ENNReal.ofReal (c * F.weight w z t)) :
    F.Proper w z ∧ (F.dy w z).map φ = volume.withDensity p := by
  have hb : F.base = volume := by rw [base, hD, Measure.restrict_univ]
  have hm : Measurable φ := (continuous_iff_continuousAt.mpr fun t ↦
    (hφ t).continuousAt).measurable
  let ν := volume.withDensity (fun t ↦ ENNReal.ofReal (c * F.weight w z t))
  have hmap : ν.map φ = volume.withDensity p := by
    ext1 s h
    rw [Measure.map_apply hm h, withDensity_apply _ (hm h), withDensity_apply _ h]
    simp_rw [← hj]
    rw [← lintegral_image_eq_lintegral_abs_deriv_mul (hm h)
      (fun t _ ↦ (hφ t).hasDerivWithinAt) hinj.injOn p, image_preimage_eq_inter_range,
      ← lintegral_indicator (h.inter hr), ← lintegral_indicator h]
    apply lintegral_congr_ae
    filter_upwards [hs] with y hy
    by_cases hmem : y ∈ range φ
    · by_cases hys : y ∈ s
      · rw [indicator_of_mem (show y ∈ s ∩ range φ from ⟨hys, hmem⟩),
          indicator_of_mem hys]
      · rw [indicator_of_notMem (show y ∉ s ∩ range φ from fun h' ↦ hys h'.1),
          indicator_of_notMem hys]
    · simp [Set.indicator, hmem, hy hmem]
  have hprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mp (hmap.symm ▸ hp)
  have hl : Measurable (F.logWeight w z) := by
    have ha : Continuous F.A := continuous_iff_continuousAt.mpr fun t ↦
      (F.hasDerivAt_A (show t ∈ F.domain by rw [hD]; trivial)).continuousAt
    exact (continuous_const.mul (ha.sub (continuous_id'.mul continuous_const))).measurable
  obtain ⟨hi, _, he⟩ := normalized_tilt hl hc hprob
  rw [Proper, dy, hb, he]
  exact ⟨hi, hmap⟩

end CQL.ExponentialLearning
