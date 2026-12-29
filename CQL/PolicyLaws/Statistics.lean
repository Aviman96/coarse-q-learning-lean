module

public import CQL.PolicyLaws.Update
public import CQL.PolicyLaws.States
public import CQL.Probability.CalendarNoise
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# The observed reward, the brand statistic and the valuation increment

At date zero the brand statistic is zero on competitor purchases.
The direct observation then equals two. Both statistics have finite
second moments. The harmonic gain for the first observation is one half.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
namespace CQL.Prominence.PolicyLaw
open Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Draws Ω ProductArm State} {p : Rule 3}

theorem brand_statistic (h : Samples p X P) :
    ∀ᵐ x ∂P, innovation X x = if X.choice 0 x = 0 then reward X 0 x else 0 := by
  filter_upwards [first_observation h, update h] with x hx he
  rw [he, hx.1, hx.2]
  rcases X.arm 0 x with i | i
  · rfl
  · fin_cases i <;> rfl

variable [IsProbabilityMeasure P]

private theorem arm_memLp (h : Samples p X P) (f : ProductArm → ℝ) :
    MemLp (fun x => f (X.arm 0 x)) 2 P := by
  unfold Samples at h
  let := h.armDiscrete
  exact MemLp.of_bound ((Measurable.of_discrete (f := f)).comp
    (h.armMeasurable 0)).aestronglyMeasurable (∑ a, ‖f a‖)
    (.of_forall fun x => Finset.single_le_sum (fun a _ => norm_nonneg (f a)) (Finset.mem_univ _))

theorem square_integrable (h : Samples p X P) :
    MemLp (reward X 0) 2 P ∧ MemLp (innovation X) 2 P :=
  ⟨(memLp_congr_ae (show reward X 0 =ᵐ[P] fun x => Physical.utility market (X.arm 0 x)
      from (first_observation h).mono fun _ e => e.2)).mpr (arm_memLp h _),
    (memLp_congr_ae (show innovation X =ᵐ[P] fun x => brandPayoff (X.arm 0 x)
      from update h)).mpr (arm_memLp h _)⟩

theorem reward_moment (h : Samples p X P) {n : ℕ} (hn : 0 < n) :
    (∫ x, reward X 0 x ^ n ∂P) = moment p n + 2^n * competitorShare market p 0 0 := by
  have he : (fun x => reward X 0 x ^ n) =ᵐ[P] fun x => Physical.utility market (X.arm 0 x) ^ n :=
    (first_observation h).mono fun _ e => congrArg (· ^ n) e.2
  rw [integral_congr_ae he, first_expectation h (fun a => Physical.utility market a ^ n),
    ← observation_moment h hn, first_expectation h (fun a => brandPayoff a ^ n)]
  simp [Physical.utility, brandPayoff, market, zero_pow hn.ne']

theorem reward_statistics (h : Samples p X P) :
    (∫ x, reward X 0 x ∂P) = moment p 1 + 2 * competitorShare market p 0 0 ∧
    ProbabilityTheory.variance (reward X 0) P =
      moment p 2 + 4 * competitorShare market p 0 0 -
        (moment p 1 + 2 * competitorShare market p 0 0)^2 := by
  have he : (∫ x, reward X 0 x ∂P) = moment p 1 + 2 * competitorShare market p 0 0 := by
    simpa only [pow_one] using reward_moment h (n := 1) one_pos
  refine ⟨he, ?_⟩
  rw [ProbabilityTheory.variance_eq_sub (square_integrable h).1, he]
  change (∫ x, reward X 0 x ^ 2 ∂P) - _ = _
  rw [reward_moment h (by decide : 0 < 2), show (2 : ℝ)^2 = 4 by norm_num]

theorem first_valuation_mean (h : Samples p X P) :
    (∫ x, pathValue X weights start 1 x 0 ∂P) = moment p 1 / 2 := by
  have he := (innovation_statistics h).1
  change (∫ x, 2 * pathValue X weights start 1 x 0 ∂P) = _ at he
  rw [integral_const_mul] at he
  linarith

theorem innovation_variance (h : Samples p X P) :
    ProbabilityTheory.variance (innovation X) P = variance p ∧
    ProbabilityTheory.variance (fun x => pathValue X weights start 1 x 0) P = variance p / 4 := by
  have he : ProbabilityTheory.variance (innovation X) P = variance p :=
    (ProbabilityTheory.variance_eq_sub (square_integrable h).2).trans (innovation_statistics h).2
  refine ⟨he, ?_⟩
  unfold innovation at he
  rw [ProbabilityTheory.variance_const_mul] at he
  linarith

/-- The active brand coordinate in the physical model. -/
def brand (p : Rule 3) : (physical p).ActiveClass :=
  ⟨0, (Physical.active market p (uniformKernel Physical.classOf) 0).mpr (.inl (by decide))⟩

/-- This is the centered calendar innovation in the actual learning process. -/
def centered (p : Rule 3) (X : Draws Ω ProductArm State) :=
  rewardInnovation (physical p) X 0 weights start (brand p) 0

theorem first_diagonal (h : Samples p X P) :
    ProbabilityTheory.covariance (centered p X) (centered p X) P = variance p := by
  let c := rewardMass (physical p).reducedTree 0 ((physical p).restrictValuation start) (brand p)
  have he : centered p X =ᵐ[P] fun x => innovation X x - c := by
    filter_upwards [brand_statistic h] with x hx
    change indicatedReward X 0 0 x - c = _
    rw [hx]
    by_cases h0 : X.choice 0 x = 0 <;> simp [indicatedReward, choiceIndicator, visitIndicator, h0]
  have hm : MemLp (centered p X) 2 P := by
    unfold Samples at h
    exact (h.rewardInnovation_moments (moments p) 0 (brand p)).2.1
  rw [ProbabilityTheory.covariance_self hm.aemeasurable, ProbabilityTheory.variance_congr he,
    ProbabilityTheory.variance_sub_const (square_integrable h).2.aestronglyMeasurable]
  exact (innovation_variance h).1

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Y : Draws Ω' ProductArm State}

theorem covariance_change (h : Samples initial X P) (h' : Samples sparse Y Q) :
    ProbabilityTheory.covariance (centered sparse Y) (centered sparse Y) Q -
      ProbabilityTheory.covariance (centered initial X) (centered initial X) P = 1/9 := by
  rw [first_diagonal h, first_diagonal h']
  exact distinct_observation_moments.2.2.2.1

/-- Direct rewards and the brand statistic have different means. The rival
contribution to the first and second moments is the same under both rules. -/
theorem first_statistics (h : Samples initial X P) (h' : Samples sparse Y Q) :
    (∫ x, reward X 0 x ∂P) = 79/360 ∧ (∫ y, reward Y 0 y ∂Q) = 79/360 ∧
    (∫ x, innovation X x ∂P) = -(23/120) ∧ (∫ y, innovation Y y ∂Q) = -(23/120) ∧
    ProbabilityTheory.variance (reward Y 0) Q - ProbabilityTheory.variance (reward X 0) P = 1/9 ∧
    ProbabilityTheory.variance (innovation Y) Q - ProbabilityTheory.variance (innovation X) P = 1/9 ∧
    ProbabilityTheory.variance (fun y => pathValue Y weights start 1 y 0) Q -
      ProbabilityTheory.variance (fun x => pathValue X weights start 1 x 0) P = 1/36 := by
  obtain ⟨m,v⟩ := reward_statistics h
  obtain ⟨m',v'⟩ := reward_statistics h'
  obtain ⟨i,u⟩ := innovation_variance h
  obtain ⟨i',u'⟩ := innovation_variance h'
  rw [m,m',v,v',i,i',u,u',(innovation_statistics h).1,(innovation_statistics h').1]
  norm_num [variance, moment, brandProbability, promotedRate, competitiveRate, competitorShare,
    fullDenom, expValue, frequency, promotedStateMass, competitiveStateMass, market, initial,
    sparse, mean, Fin.sum_univ_three]

end CQL.Prominence.PolicyLaw
