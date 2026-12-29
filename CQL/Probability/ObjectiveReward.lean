module

public import CQL.Probability.ObjectiveSampling
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The reward law at a class-menu incidence

Appendix A, lines 125–157 (physical PDF page 48). The two levels of
mixing first choose a physical menu in the fiber and then a representative
in that menu. The integration formula also applies to unbounded statistics.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace CQL.Probability

variable {A S : Type*} [Fintype A] [DecidableEq A] [DecidableEq S]
variable (D : ObjectiveModel A S) (R : RewardLaws A)

theorem rawMenuMass_nonneg (w : Finset S) : 0 ≤ rawMenuMass D w :=
  Finset.sum_nonneg fun p _ => D.mass_nonneg p

theorem menuPosterior_sum {w : Finset S} (hw : 0 < rawMenuMass D w) :
    (∑ p : PhysicalMenu A with p.val.image D.classOf = w,
      D.mass p / rawMenuMass D w) = 1 := by
  rw [← Finset.sum_div]
  exact div_self hw.ne'

theorem mixture_probability {w : Finset S} {s : S} (hw : 0 < rawMenuMass D w) (hs : s ∈ w) :
    IsProbabilityMeasure (mixture D R w s) := by
  let (a : A) : IsProbabilityMeasure (R.law a) := R.probability a
  constructor
  unfold mixture
  simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  calc
    _ = ∑ p : PhysicalMenu A with p.val.image D.classOf = w,
        ENNReal.ofReal (D.mass p / rawMenuMass D w) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => D.implementation.nonneg p s a),
        D.implementation.sum_one p s (by simpa [(Finset.mem_filter.mp hp).2] using hs),
        ENNReal.ofReal_one, mul_one]
    _ = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => div_nonneg (D.mass_nonneg p) hw.le),
        menuPosterior_sum D hw, ENNReal.ofReal_one]

theorem integrable_mixture {g : ℝ → ℝ} (hg : ∀ a, Integrable g (R.law a))
    (w : Finset S) (s : S) : Integrable g (mixture D R w s) := by
  apply integrable_finsetSum_measure.mpr
  intro p _
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  exact integrable_finsetSum_measure.mpr fun a _ => (hg a).smul_measure ENNReal.ofReal_ne_top

theorem integral_mixture {g : ℝ → ℝ} (hg : ∀ a, Integrable g (R.law a))
    (w : Finset S) (s : S) :
    ∫ r, g r ∂mixture D R w s =
      ∑ p : PhysicalMenu A with p.val.image D.classOf = w, (D.mass p / rawMenuMass D w) *
        ∑ a ∈ representatives D.classOf p s, D.implementation.weight p s a * ∫ r, g r ∂R.law a := by
  unfold mixture
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp (integrable_mixture D R hg w s))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (D.mass_nonneg p) (rawMenuMass_nonneg D w)),
    integral_finsetSum_measure (fun a _ => (hg a).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal (D.implementation.nonneg _ _ _), smul_eq_mul]

theorem RewardMoments.integrable {M₂ : ℝ} (h : RewardMoments D R M₂) (a : A) :
    Integrable (fun r : ℝ => r) (R.law a) := by
  let := R.probability a
  exact ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (h.squareIntegrable a)).integrable one_le_two

theorem integral_mixture_id {M₂ : ℝ} (h : RewardMoments D R M₂) (w : Finset S) (s : S) :
    (∫ r : ℝ, r ∂mixture D R w s) = rawMean D w s := by
  rw [integral_mixture D R (h.integrable D R)]
  unfold rawMean physicalMean
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [h.mean, div_mul_eq_mul_div]

theorem integral_mixture_sq_le {M₂ : ℝ} (h : RewardMoments D R M₂) {w : Finset S} {s : S}
    (hw : 0 < rawMenuMass D w) (hs : s ∈ w) :
    (∫ r : ℝ, r ^ 2 ∂mixture D R w s) ≤ M₂ := by
  rw [integral_mixture D R h.squareIntegrable]
  calc
    _ ≤ ∑ p : PhysicalMenu A with p.val.image D.classOf = w, (D.mass p / rawMenuMass D w) * M₂ := by
      refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (div_nonneg (D.mass_nonneg p) hw.le)
      calc
        _ ≤ ∑ a ∈ representatives D.classOf p s, D.implementation.weight p s a * M₂ :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h.secondMoment a) (D.implementation.nonneg _ _ _)
        _ = M₂ := by
          rw [← Finset.sum_mul, D.implementation.sum_one p s (by simpa [(Finset.mem_filter.mp hp).2] using hs),
            one_mul]
    _ = M₂ := by rw [← Finset.sum_mul, menuPosterior_sum D hw, one_mul]

variable [Fintype S]

theorem rawMean_eq_reducedPayoff (i : Incidence D.reducedSupport) :
    rawMean D (D.originalMenu i.1.val) i.2.val.val = D.reducedTree.parameters.payoff i := by
  unfold rawMean rawMenuMass
  rw [← D.fiberMass_eq_original, ← D.sum_fiber_eq_original]
  rfl

theorem mixture_incidence_mean {M₂ : ℝ} (h : RewardMoments D R M₂) (i : Incidence D.reducedSupport) :
    (∫ r : ℝ, r ∂mixture D R (D.originalMenu i.1.val) i.2.val.val) = D.reducedTree.parameters.payoff i :=
  (integral_mixture_id D R h _ _).trans (rawMean_eq_reducedPayoff D i)

end CQL.Probability
