module

public import CQL.Bayesian.BetaBound
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating the head bound

Use the full interval length, independent of the target, and pass to
real measures only after checking finiteness of the beta law.
-/

@[expose] public section
noncomputable section
namespace CQL.Bayesian.Thickness
open ProbabilityTheory MeasureTheory
open scoped ENNReal
variable {q r a b d : ℝ}

theorem measurable_window (q r : ℝ) : MeasurableSet (window q r) := measurableSet_Ioo

theorem window_mass (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hd' : b-1 ≤ d)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    factor a b d * r ^ excess a * residual q r ^ d * (r/4) ≤
      (betaMeasure a b).real (window q r) := by
  let c := factor a b d * r ^ excess a * residual q r ^ d
  have hc : 0 ≤ c := by
    have := factor_pos ha hb d
    have := residual_pos hq' hr
    unfold c
    positivity
  have := isProbabilityMeasureBeta ha hb
  have hm : ENNReal.ofReal (c * (r/4)) ≤ betaMeasure a b (window q r) := by
    rw [betaMeasure, withDensity_apply _ (measurable_window q r), ENNReal.ofReal_mul hc]
    have hv : volume (window q r) = ENNReal.ofReal (r/4) := by
      rw [window, Real.volume_Ioo, length]
    rw [← hv, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurable_window q r)] with t ht
    exact beta_lower ha hb hd hd' hq hq' hr hr' ht
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hm

end CQL.Bayesian.Thickness
