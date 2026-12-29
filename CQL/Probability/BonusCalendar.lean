module

public import CQL.Probability.BonusSampling
public import CQL.Probability.CalendarReward
public import CQL.Probability.OnlineInnovations

/-!
# Ordinary calendar innovations under the bonus-adjusted class law

December 24, A.11 (p. 60) and A.5 (lines 2227–2244). The pre-menu
centers use the updated scores, but the increments contain only indicators
and raw rewards. In particular no expectation is taken of a bonus.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace CQL.Probability.VanishingBonuses

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem centeredCalendar (F : Filtration ℕ mΩ) (χ : ℝ) (hχ : 0 ≤ χ)
    (r m : ℕ → Ω → ℝ) (hr : ∀ k, Measurable[F (k+1)] (r k))
    (hL : ∀ k, MemLp (r k) 2 P) {M : ℝ}
    (hM : ∀ k, P[(r k)^2 | F k] ≤ᵐ[P] fun _ => M)
    (hc : ∀ k, P[r k | F k] =ᵐ[P] m k) :
    ∀ᵐ x ∂P, CalendarLimits χ (fun k => r k x - m k x) := by
  let d := fun k => r k - P[r k | F k]
  have moments (k : ℕ) := onlineInnovation_moments (F.le k) (hL k) (hM k)
  have hd (k : ℕ) : Measurable[F (k+1)] (d k) := (hr k).sub
    (stronglyMeasurable_condExp.measurable.mono (F.mono (Nat.le_succ k)) le_rfl)
  have budget (k : ℕ) : (∫ x, d k x ^ 2 ∂P) ≤ M := by
    calc
      _ = ∫ x, P[(d k)^2 | F k] x ∂P := (integral_condExp (F.le k)).symm
      _ ≤ ∫ _ : Ω, M ∂P := integral_mono_ae integrable_condExp (integrable_const _) (moments k).2.2
      _ = M := by simp
  filter_upwards [ae_calendarLimits χ hχ hd (fun k => (moments k).1)
    (fun k => (moments k).2.1) budget, ae_all_iff.mpr hc] with x hx he
  simpa only [d, Pi.sub_apply, he] using hx

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S}
variable {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
variable {b : ℕ → Ω → Valuation D.ActiveClass}

private def test (s : S) (f : ℝ → ℝ) (y : ObjectiveObservation A S) : ℝ :=
  if y.2.1 = s then f y.2.2.2 else 0

omit [Fintype A] [Fintype S] in
private theorem test_measurable [MeasurableSingletonClass S] (s : S) {f : ℝ → ℝ}
    (hf : Measurable f) : Measurable (test (A := A) s f) :=
  Measurable.ite (measurable_snd.fst (measurableSet_singleton s))
    (hf.comp measurable_snd.snd.snd) measurable_const

/-- Integrating one test function handles both the indicator and the signed
reward contribution. The finite physical menu sum includes zero-mass menus. -/
private theorem test_integral [MeasurableSingletonClass S] (D : ObjectiveModel A S)
    (R : RewardLaws A) (β : Sensitivity) (v : Valuation S) (s : S)
    {f : ℝ → ℝ} (hf : Measurable f) (hint : ∀ a, Integrable f (R.law a)) :
    (∫ y, test s f y ∂physicalStep D R β v) =
      ∑ p, D.mass p * logit β v (p.val.image D.classOf) s *
        physicalMean D.implementation (fun a => ∫ r, f r ∂R.law a) p s := by
  let g := test (A := A) s f
  have hg : Measurable g := test_measurable s hf
  have tag (p : PhysicalMenu A) (t : S) (a : A) : Measurable (fun r : ℝ => (p,t,a,r)) := by fun_prop
  have hi (p : PhysicalMenu A) (t : S) (a : A) :
      Integrable g ((R.law a).map fun r => (p,t,a,r)) := by
    rw [integrable_map_measure hg.aestronglyMeasurable (tag p t a).aemeasurable]
    by_cases he : t = s
    · simpa [g, test, Function.comp_def, he] using hint a
    · simp [g, test, Function.comp_def, he]
  have hrow (p : PhysicalMenu A) (t : S) :
      Integrable g (∑ a ∈ representatives D.classOf p t,
        ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) t * D.implementation.weight p t a) •
          (R.law a).map fun r => (p,t,a,r)) :=
    integrable_finsetSum_measure.mpr fun a _ => (hi p t a).smul_measure ENNReal.ofReal_ne_top
  unfold physicalStep
  rw [integral_finsetSum_measure (fun p _ => integrable_finsetSum_measure.mpr (fun t _ => hrow p t))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum_measure (fun t _ => hrow p t)]
  have one (t : S) : (∫ y, g y ∂(∑ a ∈ representatives D.classOf p t,
        ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) t * D.implementation.weight p t a) •
          (R.law a).map fun r => (p,t,a,r))) =
      if t = s then D.mass p * logit β v (p.val.image D.classOf) t *
        physicalMean D.implementation (fun a => ∫ r, f r ∂R.law a) p t else 0 := by
    rw [integral_finsetSum_measure (fun a _ => (hi p t a).smul_measure ENNReal.ofReal_ne_top)]
    simp_rw [integral_smul_measure,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (D.mass_nonneg p) (logit_nonneg _ _ _ _))
        (D.implementation.nonneg _ _ _)), smul_eq_mul]
    have htag (a : A) := integral_map (μ := R.law a) (tag p t a).aemeasurable hg.aestronglyMeasurable
    simp_rw [htag]
    by_cases he : t = s
    · simp [he, g, test, physicalMean, Finset.mul_sum, mul_assoc]
    · simp [he, g, test]
  simp_rw [one]
  simp

namespace Sampling

variable (h : Sampling D R X P β κ v₀ b) (hb : ∀ k, Measurable[beforeMenu X k] (b k))
include h hb

private theorem tested (k : ℕ) (s : S) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : ∀ a, Integrable f (R.law a))
    (hy : Integrable (fun x => choiceIndicator X k s x * f (reward X k x)) P) :
    P[fun x => choiceIndicator X k s x * f (reward X k x) | beforeMenu X k] =ᵐ[P]
      fun x => ∑ p, D.mass p * logit β (value D X κ v₀ b k x) (p.val.image D.classOf) s *
        physicalMean D.implementation (fun a => ∫ r, f r ∂R.law a) p s := by
  let := h.classDiscrete
  have eqn : test s f ∘ physical X k = fun x => choiceIndicator X k s x * f (reward X k x) := by
    funext x
    by_cases hs : X.choice k x = s <;> simp [test,physical,choiceIndicator,visitIndicator,hs]
  rw [← eqn] at hy ⊢
  exact ((h.physicalStepLaw hb k).condExp_integral (h.filtration.le k) (h.physicalMeasurable k)
    (fun x => physicalStep_probability D R β _) (test_measurable s hf) hy).trans
      (.of_forall fun x => test_integral D R β _ s hf hi)

/-- Calendar centering is at the original unperturbed functions of the
current score. Neither integral contains a bonus as a summand. -/
theorem conditionalMeans (hm : RewardMoments D R M₂) (k : ℕ) (s : S) :
    (P[choiceIndicator X k s | beforeMenu X k] =ᵐ[P]
      fun x => D.physicalPropensity β (value D X κ v₀ b k x) s) ∧
    (P[indicatedReward X k s | beforeMenu X k] =ᵐ[P]
      fun x => D.physicalRewardMass β (value D X κ v₀ b k x) s) := by
  let := h.classDiscrete
  let (a : A) := R.probability a
  have I : Measurable (choiceIndicator X k s) :=
    Measurable.ite ((h.classMeasurable k) (measurableSet_singleton s)) measurable_const measurable_const
  have hI : MemLp (choiceIndicator X k s) ⊤ P := MemLp.of_bound I.aestronglyMeasurable 1
    (.of_forall fun x => by unfold choiceIndicator visitIndicator; split <;> norm_num)
  have hR := (memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).mpr
    ((h.adaptiveMoments hm).squareIntegrable k)
  constructor
  · have one := h.tested hb k s (f := fun _ => 1) measurable_const (fun _ => integrable_const _)
      (by simpa only [mul_one] using hI.integrable (by simp))
    simp only [mul_one] at one
    refine one.trans (.of_forall fun x => ?_)
    apply Finset.sum_congr rfl
    intro p _
    by_cases hs : s ∈ p.val.image D.classOf
    · simp [physicalMean, D.implementation.sum_one p s hs]
    · simp [hs]
  · have he := h.tested hb k s (f := id) measurable_id (hm.integrable D R)
      ((hI.mul hR).integrable one_le_two)
    refine he.trans (.of_forall fun x => ?_)
    simp only [id_eq,hm.mean,ObjectiveModel.physicalRewardMass,Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hs : s ∈ p.val.image D.classOf <;> simp [hs]

/-- Simultaneous raw innovation limits in physical chronological order,
including the harmonic series with any fixed nonnegative calendar shift. -/
theorem calendar (hm : RewardMoments D R M₂) (χ : ℝ) (hχ : 0 ≤ χ) :
    ∀ᵐ x ∂P, ∀ s : S,
      CalendarLimits χ (fun k => choiceIndicator X k s x -
        D.physicalPropensity β (value D X κ v₀ b k x) s) ∧
      CalendarLimits χ (fun k => indicatedReward X k s x -
        D.physicalRewardMass β (value D X κ v₀ b k x) s) := by
  let := h.classDiscrete
  let F := h.filtration
  let am := h.adaptiveMoments hm
  rw [ae_all_iff]
  intro s
  have hi (k : ℕ) : Measurable[F (k+1)] (choiceIndicator X k s) :=
    Measurable.ite ((historyInfo_eval (physical X) (Nat.lt_succ_self k)).snd.fst
      (measurableSet_singleton s)) measurable_const measurable_const
  have hI (k : ℕ) : MemLp (choiceIndicator X k s) 2 P :=
    MemLp.of_bound ((hi k).mono (F.le _) le_rfl).aestronglyMeasurable 1
      (.of_forall fun x => by unfold choiceIndicator visitIndicator; split <;> norm_num)
  have iBound (k : ℕ) : P[(choiceIndicator X k s)^2 | F k] ≤ᵐ[P] fun _ => (1:ℝ) := by
    rw [← condExp_const (μ := P) (F.le k) (1 : ℝ)]
    exact condExp_mono (hI k).integrable_sq (integrable_const _) (.of_forall fun x => by
      change choiceIndicator X k s x ^ 2 ≤ 1
      unfold choiceIndicator visitIndicator
      split <;> norm_num)
  have hY (k : ℕ) : MemLp (indicatedReward X k s) 2 P := by
    have hr := (memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).mpr
      (am.squareIntegrable k)
    have htop : MemLp (choiceIndicator X k s) ⊤ P :=
      MemLp.of_bound ((hi k).mono (F.le _) le_rfl).aestronglyMeasurable 1
        (.of_forall fun x => by unfold choiceIndicator visitIndicator; split <;> norm_num)
    exact htop.mul hr
  have yBound (k : ℕ) : P[(indicatedReward X k s)^2 | F k] ≤ᵐ[P] fun _ => M₂ := by
    have hmono := condExp_mono (m := F k) integrable_condExp (integrable_const M₂)
      (am.conditionalSecondMoment k)
    rw [condExp_const (F.le k)] at hmono
    have bound := (condExp_condExp_of_le (beforeMenu_le_beforeReward X k)
      (h.beforeReward_le k) (f := fun x => reward X k x ^ 2) (μ := P)).symm.le.trans hmono
    refine (condExp_mono (m := F k) (hY k).integrable_sq (am.squareIntegrable k) ?_).trans bound
    exact .of_forall fun x => by
      change indicatedReward X k s x ^ 2 ≤ reward X k x ^ 2
      by_cases hs : X.choice k x = s <;> simp [indicatedReward,choiceIndicator,visitIndicator,hs,sq_nonneg]
  exact (centeredCalendar F χ hχ (fun k => choiceIndicator X k s)
    (fun k x => D.physicalPropensity β (value D X κ v₀ b k x) s)
    hi hI iBound (fun k => (h.conditionalMeans hb hm k s).1)).and
    (centeredCalendar F χ hχ (fun k => indicatedReward X k s)
      (fun k x => D.physicalRewardMass β (value D X κ v₀ b k x) s)
      (fun k => (hi k).mul (rewardKnownNext X k)) hY yBound
      (fun k => (h.conditionalMeans hb hm k s).2))

end Sampling

end CQL.Probability.VanishingBonuses
