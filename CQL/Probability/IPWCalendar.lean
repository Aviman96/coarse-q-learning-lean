module

public import CQL.Probability.IPWSampling
public import CQL.Probability.IPWSeries
public import CQL.Probability.CalendarReward

/-!
# The four converging noise series for A.9

The two pre-menu centers are computed by integrating the indicated
raw observations, as in the physical calculation for the bonus law.
An integer cutoff localizes the multiplier of the indicator innovation.
This prevents use of pathwise boundedness as a bound in expectation.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace CQL.Probability.IPW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def clip (n : ℕ) (u : ℝ) : ℝ := min (n : ℝ) (max (-(n : ℝ)) u)

theorem clip_bound (n : ℕ) (u : ℝ) : |clip n u| ≤ n := by
  exact abs_le.mpr ⟨le_min (by linarith [Nat.cast_nonneg (α := ℝ) n]) (le_max_left _ _),
    min_le_left _ _⟩

theorem clip_eq (n : ℕ) {u : ℝ} (h : |u| ≤ n) : clip n u = u := by
  rw [clip, max_eq_right (abs_le.mp h).1, min_eq_right (abs_le.mp h).2]

variable {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S}
variable {β : Sensitivity} {ℓ : Valuation S} {v₀ : Valuation S} {M₂ : ℝ}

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

variable (h : Sampling D R X P β ℓ v₀)
include h

private theorem tested (k : ℕ) (s : S) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : ∀ a, Integrable f (R.law a))
    (hy : Integrable (fun x => choiceIndicator X k s x * f (reward X k x)) P) :
    P[fun x => choiceIndicator X k s x * f (reward X k x) | beforeMenu X k] =ᵐ[P]
      fun x => ∑ p, D.mass p * logit β (value X ℓ v₀ k x) (p.val.image D.classOf) s *
        physicalMean D.implementation (fun a => ∫ r, f r ∂R.law a) p s := by
  let := h.classDiscrete
  have eqn : test s f ∘ physical X k = fun x => choiceIndicator X k s x * f (reward X k x) := by
    funext x
    by_cases hs : X.choice k x = s <;> simp [test,physical,choiceIndicator,visitIndicator,hs]
  rw [← eqn] at hy ⊢
  exact ((h.physicalStepLaw k).condExp_integral (h.filtration.le k) (h.physicalMeasurable k)
    (fun x => physicalStep_probability D R β _) (test_measurable s hf) hy).trans
      (.of_forall fun x => test_integral D R β _ s hf hi)

/-- Calendar centering is at the original unperturbed functions of the
current score, evaluated before the draw. -/
theorem conditionalMeans (hm : RewardMoments D R M₂) (k : ℕ) (s : S) :
    (P[choiceIndicator X k s | beforeMenu X k] =ᵐ[P]
      fun x => D.physicalPropensity β (value X ℓ v₀ k x) s) ∧
    (P[indicatedReward X k s | beforeMenu X k] =ᵐ[P]
      fun x => D.physicalRewardMass β (value X ℓ v₀ k x) s) := by
  let := h.classDiscrete
  let (a : A) := R.probability a
  have I : Measurable (choiceIndicator X k s) :=
    Measurable.ite ((h.classMeasurable k) (measurableSet_singleton s)) measurable_const measurable_const
  have hI : MemLp (choiceIndicator X k s) ⊤ P := MemLp.of_bound I.aestronglyMeasurable 1
    (.of_forall fun x => by unfold choiceIndicator visitIndicator; split <;> norm_num)
  have hR := (memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).mpr
    ((h.adaptiveMoments hm).squareIntegrable k)
  constructor
  · have one := h.tested k s (f := fun _ => 1) measurable_const (fun _ => integrable_const _)
      (by simpa only [mul_one] using hI.integrable (by simp))
    simp only [mul_one] at one
    refine one.trans (.of_forall fun x => ?_)
    apply Finset.sum_congr rfl
    intro p _
    by_cases hs : s ∈ p.val.image D.classOf
    · simp [physicalMean, D.implementation.sum_one p s hs]
    · simp [hs]
  · have he := h.tested k s (f := id) measurable_id (hm.integrable D R)
      ((hI.mul hR).integrable one_le_two)
    refine he.trans (.of_forall fun x => ?_)
    simp only [id_eq,hm.mean,ObjectiveModel.physicalRewardMass,Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hs : s ∈ p.val.image D.classOf <;> simp [hs]


theorem arm_series (hm : RewardMoments D R M₂) (s : S) :
    ∀ᵐ x ∂P, Series (fun k => weight X ℓ k x s * choiceIndicator X k s x *
      (reward X k x - D.mean (X.arm k x))) := by
  let := h.classDiscrete
  let am := h.adaptiveMoments hm
  let w (k : ℕ) (x : Ω) := weight X ℓ k x s * choiceIndicator X k s x
  have hw (k : ℕ) : Measurable[beforeReward X k] (w k) :=
    ((weight_measurable D X ℓ k s).mono (am.before k) le_rfl).mul
      (Measurable.ite ((am.choiceKnown k) (measurableSet_singleton s))
        measurable_const measurable_const)
  have bound (k : ℕ) (x : Ω) : |w k x| ≤ scale k := by
    obtain ⟨hp, hb⟩ := weight_bounds X ℓ k x s
    by_cases hs : X.choice k x = s
    · simpa [w, choiceIndicator, visitIndicator, hs, abs_of_pos hp] using hb
    · simp [w, choiceIndicator, visitIndicator, hs, (scale_pos k).le]
  exact weighted_series h.filtration (beforeReward X) am.before am.after
    (reward X) (fun k x => D.mean (X.arm k x)) w am.rewardKnownNext
    (fun k => (memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).mpr
      (am.squareIntegrable k)) am.centerKnown am.conditionalMean am.conditionalSecondMoment
    hw scale bound scale_square

theorem preMenu_series (hm : RewardMoments D R M₂) (s : S) :
    ∀ᵐ x ∂P,
      Series (fun k => fast k * (choiceIndicator X k s x -
        D.physicalPropensity β (value X ℓ v₀ k x) s)) ∧
      Series (fun k => weight X ℓ k x s * (indicatedReward X k s x -
        D.physicalRewardMass β (value X ℓ v₀ k x) s)) ∧
      ∀ n : ℕ, Series (fun k => weight X ℓ k x s * clip n (value X ℓ v₀ k x s) *
        (choiceIndicator X k s x - D.physicalPropensity β (value X ℓ v₀ k x) s)) := by
  let := h.classDiscrete
  let F := h.filtration
  let am := h.adaptiveMoments hm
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

  let V := value X ℓ v₀
  let L (k : ℕ) (x : Ω) := D.physicalPropensity β (V k x) s
  let Y (k : ℕ) (x : Ω) := D.physicalRewardMass β (V k x) s
  let W (k : ℕ) (x : Ω) := weight X ℓ k x s
  have hv (k : ℕ) : Measurable[F k] (V k) :=
    (history_measurable D X ℓ v₀ k).2.mono (observedInfo_le_beforeMenu D X k) le_rfl
  have hL (k : ℕ) : Measurable[F k] (L k) :=
    Finset.measurable_fun_sum _ fun p _ =>
      measurable_const.mul ((measurable_logit β (p.val.image D.classOf) s).comp (hv k))
  have hmY (k : ℕ) : Measurable[F k] (Y k) :=
    Finset.measurable_fun_sum _ fun p _ =>
      (measurable_const.mul ((measurable_logit β _ s).comp (hv k))).mul measurable_const
  have hW (k : ℕ) : Measurable[F k] (W k) := weight_measurable D X ℓ k s
  have hB (k : ℕ) (x : Ω) : |W k x| ≤ scale k := by
    obtain ⟨hp, hb⟩ := weight_bounds X ℓ k x s
    exact (abs_of_pos hp).trans_le hb
  have choices := weighted_series (P := P) F F (fun _ => le_rfl) (fun k => F.mono (Nat.le_succ k))
    (fun k => choiceIndicator X k s) L
  have rewards := weighted_series (P := P) F F (fun _ => le_rfl) (fun k => F.mono (Nat.le_succ k))
    (fun k => indicatedReward X k s) Y
  refine (choices (fun k _ => fast k) hi hI hL (fun k => (h.conditionalMeans hm k s).1)
    iBound (fun _ => measurable_const) fast
    (fun k _ => (abs_of_pos (fast_pos k)).le) fast_square).and ?_
  refine (rewards W (fun k => (hi k).mul (am.rewardKnownNext k)) hY hmY
    (fun k => (h.conditionalMeans hm k s).2) yBound hW scale hB scale_square).and ?_
  apply ae_all_iff.mpr
  intro n
  let w (k : ℕ) (x : Ω) := W k x * clip n (V k x s)
  have hw (k : ℕ) : Measurable[F k] (w k) :=
    (hW k).mul (measurable_const.min (measurable_const.max ((measurable_pi_apply s).comp (hv k))))
  refine choices w hi hI hL (fun k => (h.conditionalMeans hm k s).1)
    iBound hw (fun k => scale k * n) ?_ ?_
  · intro k x
    unfold w
    rw [abs_mul]
    exact mul_le_mul (hB k x) (clip_bound n _) (abs_nonneg _) (scale_pos k).le
  · simpa only [mul_pow] using scale_square.mul_right ((n : ℝ)^2)

end Sampling

end CQL.Probability.IPW
