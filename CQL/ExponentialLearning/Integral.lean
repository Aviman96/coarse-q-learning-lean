module

public import CQL.ExponentialLearning.Levels
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar Diaconis–Ylvisaker mean identity

December 24, §5.1, footnote 41. The derivative of the unnormalized density
has zero integral on each nonempty compact level. A bound on its total
variation justifies the passage to the domain and gives absolute integrability
of the posterior mean statistic.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology

namespace CQL.ExponentialLearning.Family

variable {Ω : Type*} [MeasurableSpace Ω] (F : Family Ω)

/-- Ordinary derivative on D of the unnormalized conjugate density. -/
def slope (w z t : ℝ) : ℝ := w * (z - F.mean t) * F.weight w z t

theorem continuousOn_slope (w z : ℝ) : ContinuousOn (F.slope w z) F.domain := by
  intro t ht
  exact ((continuousAt_const.mul (continuousAt_const.sub
    (F.analyticAt_mean ht).continuousAt)).mul
      (F.hasDerivAt_weight w z ht).continuousAt).continuousWithinAt

private theorem level_integrals {w z c : ℝ} (hw : 0 < w) (hp : F.Proper w z)
    (hm : F.mean c = z) {r : ℝ} (hc : c ∈ F.level z r) :
    (∫ t in F.level z r, F.slope w z t ∂F.base) = 0 ∧
    (∫ t in F.level z r, ‖F.slope w z t‖ ∂F.base) ≤ 2 * F.weight w z c := by
  obtain ⟨a, b, he, hac, hcb, ha, hb⟩ := F.level_endpoints hw hp hc
  have hab := hac.trans hcb
  have hsub : Icc a b ⊆ F.domain := by
    rw [← he]
    exact fun _ ht ↦ ht.1
  have hL : Icc a c ⊆ F.domain := (Icc_subset_Icc_right hcb).trans hsub
  have hR : Icc c b ⊆ F.domain := (Icc_subset_Icc_left hac).trans hsub
  have hres : F.base.restrict (Icc a b) = volume.restrict (Icc a b) :=
    Measure.restrict_restrict_of_subset hsub
  have hint {x y : ℝ} (h : x ≤ y) (hs : Icc x y ⊆ F.domain) :
      IntervalIntegrable (F.slope w z) volume x y :=
    ((F.continuousOn_slope w z).mono hs).intervalIntegrable_of_Icc h
  have ftc {x y : ℝ} (h : x ≤ y) (hs : Icc x y ⊆ F.domain) :
      (∫ t in x..y, F.slope w z t) = F.weight w z y - F.weight w z x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hint h hs)
    rw [uIcc_of_le h]
    exact fun t ht ↦ F.hasDerivAt_weight w z (hs ht)
  rw [he, hres, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    ftc hab hsub]
  constructor
  · simp only [weight, logWeight, ha, hb, sub_self]
  · have left : (∫ t in a..c, ‖F.slope w z t‖) = ∫ t in a..c, F.slope w z t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hac]
      intro t ht
      have h := (F.monotone_mean (hL ht) hc.1 ht.2).trans_eq hm
      exact Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg hw.le (sub_nonneg.mpr h)) (F.weight_pos w z t).le)
    have right : (∫ t in c..b, ‖F.slope w z t‖) = ∫ t in c..b, -F.slope w z t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hcb]
      intro t ht
      have h := hm.ge.trans (F.monotone_mean hc.1 (hR ht) ht.1)
      exact Real.norm_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr h))
          (F.weight_pos w z t).le)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint hac hL).norm (hint hcb hR).norm, left, right, intervalIntegral.integral_neg,
      ftc hac hL, ftc hcb hR]
    linarith [F.weight_pos w z a, F.weight_pos w z b]

/-- No moment or boundary assumption is needed beyond propriety. -/
theorem slope_integral {w z : ℝ} (hw : 0 < w) (hp : F.Proper w z) :
    Integrable (F.slope w z) F.base ∧ (∫ t, F.slope w z t ∂F.base) = 0 := by
  obtain ⟨c, hc, hm⟩ := F.exists_mode hw hp
  have hcov : AECover F.base atTop (F.level z) := by
    refine ⟨ae_restrict_of_forall_mem F.regular.measurableSet ?_,
      fun r ↦ (F.closed_level z r).measurableSet⟩
    exact fun x hx ↦ (eventually_ge_atTop (F.potential z x)).mono fun _ ht ↦ ⟨hx, ht⟩
  have he : ∀ᶠ r in atTop, c ∈ F.level z r :=
    (eventually_ge_atTop (F.potential z c)).mono fun _ hr ↦ ⟨hc, hr⟩
  have hi : Integrable (F.slope w z) F.base := by
    refine hcov.integrable_of_integral_norm_bounded (2 * F.weight w z c) ?_
      (he.mono fun _ hr ↦ (F.level_integrals hw hp hm hr).2)
    intro r
    have hs : F.level z r ⊆ F.domain := fun _ h ↦ h.1
    rw [IntegrableOn, base, Measure.restrict_restrict_of_subset hs]
    exact ((F.continuousOn_slope w z).mono hs).integrableOn_compact (F.compact_level hw hp r)
  refine ⟨hi, hcov.integral_eq_of_tendsto 0 hi ?_⟩
  exact tendsto_const_nhds.congr' (he.mono fun _ hr ↦ (F.level_integrals hw hp hm hr).1.symm)

/-- Scalar Diaconis–Ylvisaker identity, valid for every proper conjugate density. -/
theorem dy_mean {w z : ℝ} (hw : 0 < w) (hp : F.Proper w z) :
    Integrable F.mean (F.dy w z) ∧ (∫ θ, F.mean θ ∂F.dy w z) = z := by
  have hprob := F.dy_probability hp
  obtain ⟨hi, hz⟩ := F.slope_integral hw hp
  have he (t : ℝ) : exp (F.logWeight w z t) * (z - F.mean t) = F.slope w z t / w := by
    rw [eq_div_iff hw.ne', slope, weight]
    ring
  have hint : Integrable (fun t ↦ z - F.mean t) (F.dy w z) := by
    rw [dy, integrable_tilted_iff (f := F.logWeight w z) hp]
    simp_rw [smul_eq_mul, he]
    exact hi.div_const _
  have hmean : Integrable F.mean (F.dy w z) := by
    have hs := (integrable_const z).sub hint
    simpa only [Pi.sub_def, sub_sub_cancel] using hs
  have hzero : (∫ t, z - F.mean t ∂F.dy w z) = 0 := by
    rw [dy, integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, he, integral_div, hz, zero_div]
  rw [integral_sub (integrable_const _) hmean, integral_const, probReal_univ, one_smul] at hzero
  exact ⟨hmean, (sub_eq_zero.mp hzero).symm⟩

end CQL.ExponentialLearning.Family
