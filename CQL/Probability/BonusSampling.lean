module

public import CQL.Probability.ObjectiveTransition
public import CQL.Probability.ObjectiveReward
public import CQL.Probability.FiniteConditionalIntegral
public import CQL.Probability.AdaptiveMoments

/-!
# Physical sampling with a pre-menu update bonus

December 24, Proposition A.11 (physical page 60, lines 2676–2699).
The observation in the history and in the primitive sampling law is the raw
reward. Only the harmonic update credits the bonus, and future class draws
use precisely that updated score. The bonus is indexed by retained classes.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace CQL.Probability.VanishingBonuses

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S) (v₀ : Valuation S)
variable (b : ℕ → Ω → Valuation D.ActiveClass)

/-- Zero extension is only needed to totalize the formula on null histories. -/
def credit (k : ℕ) (x : Ω) : ℝ :=
  if h : X.choice k x ∈ D.activeLabels then b k x ⟨X.choice k x, h⟩ else 0

private theorem credit_of_choice {k : ℕ} {x : Ω} {s : D.ActiveClass}
    (hs : X.choice k x = s.val) : credit D X b k x = b k x s := by
  simp only [credit, hs, dite_eq_left s.property]

def value (k : ℕ) (x : Ω) : Valuation S :=
  learningValuation κ v₀ (fun j => X.choice j x)
    (fun j => reward X j x + credit D X b j x) k

/-- The selected coordinate gets its own bonus, with the original visit gain. -/
theorem value_succ (k : ℕ) (x : Ω) (s : D.ActiveClass) :
    value D X κ v₀ b (k+1) x s.val = value D X κ v₀ b k x s.val +
      visitIndicator (fun j => X.choice j x) k s.val * gain κ (fun j => X.choice j x) k s.val *
        (reward X k x + b k x s - value D X κ v₀ b k x s.val) := by
  by_cases hs : X.choice k x = s.val
  · simp only [value, learningValuation_succ, credit_of_choice D X b (s := s) hs]
  · simp [value, learningValuation_succ, visitIndicator, hs]

/-- The bonus numerator in A.11 is accumulated only on visits. -/
theorem value_average (k : ℕ) (x : Ω) (s : D.ActiveClass) :
    let c := fun j => X.choice j x
    value D X κ v₀ b k x s.val =
      (κ.val s.val * v₀ s.val + (∑ j ∈ Finset.range k, visitIndicator c j s.val * reward X j x) +
        ∑ j ∈ Finset.range k, visitIndicator c j s.val * b j x s) /
        (κ.val s.val + visitsBefore c k s.val) := by
  have term (j : ℕ) : visitIndicator (fun t => X.choice t x) j s.val * credit D X b j x =
      visitIndicator (fun t => X.choice t x) j s.val * b j x s := by
    by_cases hs : X.choice j x = s.val
    · rw [credit_of_choice D X b (s := s) hs]
    · simp [visitIndicator, hs]
  simp only [value, learningValuation_eq_sampleAverage, mul_add, Finset.sum_add_distrib, term,
    add_assoc]

variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]

/-- The primitive assumptions of `ObjectiveSampling` with the class law evaluated
at `value`. All intermediate information fields still refer to the raw draws. -/
structure Sampling (D : ObjectiveModel A S) (R : RewardLaws A) (X : Draws Ω A S)
    (P : Measure Ω) (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S)
    (b : ℕ → Ω → Valuation D.ActiveClass) : Prop where
  classDiscrete : MeasurableSingletonClass S
  armDiscrete : MeasurableSingletonClass A
  menuMeasurable : ∀ k, Measurable (X.menu k)
  classMeasurable : ∀ k, Measurable (X.choice k)
  armMeasurable : ∀ k, Measurable (X.arm k)
  potentialMeasurable : ∀ k a, Measurable (X.potential k a)
  potentialLaw : ∀ k a, HasLaw (X.potential k a) (R.law a) P
  independentPotentials : iIndepFun (fun j : ℕ × A => X.potential j.1 j.2) P
  independentMenus : iIndepFun X.menu P
  menusIndependentOfPotentials : IndepFun (fun x k => X.menu k x)
    (fun x (j : ℕ × A) => X.potential j.1 j.2 x) P
  drawMenu : ∀ k, HasStepLaw P (beforeMenu X k) (X.menu k) (fun _ => physicalMenuLaw D)
  drawClass : ∀ k, HasStepLaw P (afterMenu X k) (X.choice k)
    (fun x => classLaw β (value D X κ v₀ b k x) ((X.menu k x).val.image D.classOf))
  implement : ∀ k, HasStepLaw P (afterClass X k) (X.arm k)
    (fun x => representativeLaw D (X.menu k x) (X.choice k x))
  freshReward : ∀ k a, Indep (information (X.potential k a)) (beforeReward X k) P

variable {D X κ v₀ b} {R : RewardLaws A} {P : Measure Ω} {β : Sensitivity} {M₂ : ℝ}

omit [MeasurableSpace A] mΩ in
/-- The filtration can be either the observed prefix or its physical enlargement. -/
theorem value_measurable [MeasurableSingletonClass S] {F : ℕ → MeasurableSpace Ω}
    (hF : Monotone F) (ho : ∀ k, historyInfo (observed D X) k ≤ F k)
    (hb : ∀ k, Measurable[F k] (b k)) (κ : Prior S) (v₀ : Valuation S) (k : ℕ) :
    Measurable[F k] (value D X κ v₀ b k) := by
  let Y (j : ℕ) (x : Ω) : Observation S :=
    ((observed D X j x).1, X.choice j x, reward X j x + credit D X b j x)
  have pastKnown : Measurable[F k] (past Y k) := by
    let _ : MeasurableSpace Ω := F k
    refine measurable_pi_iff.mpr fun j => ?_
    have hj := (historyInfo_eval (observed D X) j.isLt).mono (ho k) le_rfl
    have hc : Measurable[F k] (X.choice j.val) := hj.snd.fst
    have hr : Measurable[F k] (reward X j.val) := hj.snd.snd
    let pay (p : Ω × S) := if h : p.2 ∈ D.activeLabels then b j.val p.1 ⟨p.2,h⟩ else 0
    have ht : Measurable pay := by
      apply measurable_from_prod_countable_left
      intro s
      by_cases hs : s ∈ D.activeLabels
      · simp only [pay, dite_eq_left hs]
        exact (measurable_pi_apply _).comp ((hb j.val).mono (hF j.isLt.le) le_rfl)
      · simp only [pay, dite_eq_right hs]
        exact measurable_const
    exact hj.fst.prodMk (hc.prodMk (hr.add (ht.comp (measurable_id.prodMk hc))))
  have he : value D X κ v₀ b k = valueAtHistory κ v₀ ∘ past Y k :=
    funext fun x => (valueAtHistory_past κ v₀ Y k x).symm
  rw [he]
  exact (measurable_valueAtHistory κ v₀ k).comp pastKnown

namespace Sampling

variable (h : Sampling D R X P β κ v₀ b)
include h

theorem rewardMeasurable (k : ℕ) : Measurable (reward X k) := by
  let := h.armDiscrete
  exact (measurable_from_prod_countable_left (f := fun p : Ω × A => X.potential k p.2 p.1)
    (h.potentialMeasurable k)).comp (measurable_id.prodMk (h.armMeasurable k))

theorem physicalMeasurable (k : ℕ) : Measurable (physical X k) :=
  (h.menuMeasurable k).prodMk ((h.classMeasurable k).prodMk ((h.armMeasurable k).prodMk (h.rewardMeasurable k)))

def filtration : Filtration ℕ mΩ where
  seq := beforeMenu X
  mono' := historyInfo_mono (physical X)
  le' k := (measurable_past h.physicalMeasurable k).comap_le

theorem beforeReward_le (k : ℕ) : beforeReward X k ≤ mΩ :=
  (beforeReward_le_beforeMenu_succ X k).trans (h.filtration.le _)

theorem potentialStepLaw (k : ℕ) (a : A) :
    HasStepLaw P (beforeReward X k) (X.potential k a) (fun _ => R.law a) := by
  intro B hB
  refine ⟨measurable_const, fun H hH => ?_⟩
  rw [setLIntegral_const, inter_comm, (h.freshReward k a |>.indepSet_of_measurableSet
    ((comap_measurable _) hB) hH).measure_inter_eq_mul]
  rw [← Measure.map_apply (h.potentialMeasurable k a) hB, (h.potentialLaw k a).map_eq]

/-- The visit-count law applies to the actual observations with the primitive
mean of the arm as center. There is no moment restriction on the bonus. -/
theorem adaptiveMoments [IsProbabilityMeasure P] (hm : RewardMoments D R M₂) :
    AdaptiveMoments P h.filtration (beforeReward X) X.choice (reward X)
      (fun k x => D.mean (X.arm k x)) M₂ := by
  let := h.armDiscrete
  have law (k : ℕ) : HasStepLaw P (beforeReward X k) (reward X k) (fun x => R.law (X.arm k x)) :=
    HasStepLaw.selectFinite (h.beforeReward_le k) (armKnown X k) (h.potentialStepLaw k)
  have test (k : ℕ) := (law k).finiteConditionalIntegral (ν := R.law) (J := X.arm k)
    (h.beforeReward_le k) (h.rewardMeasurable k) (armKnown X k)
  have sq (k : ℕ) := test k (fun y => y ^ 2) (measurable_id.pow_const 2) hm.squareIntegrable
  refine ⟨inferInstance, h.classDiscrete, beforeMenu_le_beforeReward X,
    beforeReward_le_beforeMenu_succ X, fun k => (classKnown X k).mono le_sup_left le_rfl,
    fun k => (measurable_of_countable (f := D.mean)).comp (armKnown X k), rewardKnownNext X,
    fun k => (sq k).1, ?_, ?_⟩
  · exact fun k => (test k id measurable_id (hm.integrable D R)).2.trans
      (.of_forall fun x => hm.mean (X.arm k x))
  · intro k
    filter_upwards [(sq k).2] with x hx
    exact hx.trans_le (hm.secondMoment (X.arm k x))

/-- At the full pre-menu history, the original one-step kernel has the
updated score as input. The three eliminations use the physical information
sets from Appendix A. -/
theorem physicalStepLaw (hb : ∀ k, Measurable[beforeMenu X k] (b k)) (k : ℕ) :
    HasStepLaw P (beforeMenu X k) (physical X k)
      (fun x => physicalStep D R β (value D X κ v₀ b k x)) := by
  let := h.armDiscrete
  let := h.classDiscrete
  let V := value D X κ v₀ b k
  have hV : Measurable[beforeMenu X k] V :=
    value_measurable (historyInfo_mono _) (observedInfo_le_beforeMenu D X) hb κ v₀ k
  let tag (i : PhysicalMenu A × S × A) (r : ℝ) := (i.1,i.2.1,i.2.2,r)
  let J (x : Ω) := (X.menu k x,X.choice k x,X.arm k x)
  have hJ : Measurable[beforeReward X k] J :=
    ((menuKnown X k).mono (le_sup_left.trans le_sup_left) le_rfl).prodMk
      (((classKnown X k).mono le_sup_left le_rfl).prodMk (armKnown X k))
  have hR : HasStepLaw P (beforeReward X k) (physical X k)
      (fun x => (R.law (X.arm k x)).map (tag (J x))) :=
    HasStepLaw.selectFinite (h.beforeReward_le k) hJ
      (K := fun i _ => (R.law i.2.2).map (tag i))
      (Z := fun i => tag i ∘ X.potential k i.2.2)
      (fun i => (h.potentialStepLaw k i.2.2).map (f := tag i) (by dsimp [tag]; fun_prop))
  have hm : Measurable[afterClass X k] (fun x => (X.menu k x,X.choice k x)) :=
    ((menuKnown X k).mono le_sup_left le_rfl).prodMk (classKnown X k)
  have hA := HasStepLaw.eliminateFinite (F := afterClass X k) (le_sup_left.trans (h.beforeReward_le k))
    (h.armMeasurable k) (h.implement k)
    (K := fun a x => (R.law a).map (tag (X.menu k x,X.choice k x,a)))
    (fun a B _ => (Measurable.of_discrete
      (f := fun j : PhysicalMenu A × S => (R.law a).map (tag (j.1,j.2,a)) B)).comp hm) hR
  simp only [representativeLaw_singleton] at hA
  change HasStepLaw P (afterClass X k) (physical X k)
    (fun x => implementedPeriod D R (X.menu k x) (X.choice k x)) at hA
  have hC := HasStepLaw.eliminateFinite (F := afterMenu X k) (le_sup_left.trans (le_sup_left.trans (h.beforeReward_le k)))
    (h.classMeasurable k) (h.drawClass k) (K := fun s x => implementedPeriod D R (X.menu k x) s)
    (fun s B _ => (Measurable.of_discrete (f := fun p : PhysicalMenu A => implementedPeriod D R p s B)).comp
      (menuKnown X k)) hA
  simp only [classLaw_singleton] at hC
  change HasStepLaw P (afterMenu X k) (physical X k) (fun x => menuPeriod D R β (V x) (X.menu k x)) at hC
  have hM := HasStepLaw.eliminateFinite (F := beforeMenu X k) (h.filtration.le k) (h.menuMeasurable k) (h.drawMenu k)
    (K := fun p x => menuPeriod D R β (V x) p) (fun p B hB => ?_) hC
  · simpa only [physicalMenuLaw_singleton, physicalStep_rows] using hM
  · unfold menuPeriod
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun s _ => (((measurable_logit β _ s).comp hV).ennreal_ofReal).mul
      measurable_const

/-- For the learner's observed-prefix convention the raw output has the
same incidence mixture conditional on that prefix. -/
theorem observedStepLaw (hb : ∀ k, Measurable[historyInfo (observed D X) k] (b k)) (k : ℕ) :
    HasStepLaw P (historyInfo (observed D X) k) (observed D X k)
      (fun x => reducedStep D R β (value D X κ v₀ b k x)) := by
  let := h.classDiscrete
  have hh (j : ℕ) := (hb j).mono (observedInfo_le_beforeMenu D X j) le_rfl
  have hO := (h.physicalStepLaw hh k).map (measurable_observe D)
  simp only [map_physicalStep_observe] at hO
  apply hO.of_le (observedInfo_le_beforeMenu D X k)
  intro B hB
  exact (Measure.measurable_coe hB).comp ((measurable_reducedStep D R β).comp
    (value_measurable (historyInfo_mono _) (fun _ => le_rfl) hb κ v₀ k))

/-- The probability of ever choosing a discarded label vanishes. -/
theorem activeChoices (hb : ∀ k, Measurable[beforeMenu X k] (b k)) :
    ∀ᵐ x ∂P, ∀ k, X.choice k x ∈ D.activeLabels := by
  let := h.classDiscrete
  let bad : Set (ObjectiveObservation A S) := {y | y.2.1 ∉ D.activeLabels}
  have mb : MeasurableSet bad :=
    measurable_snd.fst (MeasurableSet.of_discrete (s := {s | s ∉ D.activeLabels}))
  have zero (v : Valuation S) : physicalStep D R β v bad = 0 := by
    rw [physicalStep_apply D R β v mb]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun s _ =>
      Finset.sum_eq_zero fun a ha => ?_
    rcases (D.mass_nonneg p).eq_or_lt with hz | hp
    · simp [← hz]
    · have hs : s ∈ D.activeLabels := (D.mem_activeLabels s).mpr
        ⟨p,hp,(representatives_nonempty_iff _ _ _).mp ⟨a,ha⟩⟩
      have empty : (fun r : ℝ => (p,s,a,r)) ⁻¹' bad = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hr => hr hs
      simp [empty]
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  change P ((physical X k) ⁻¹' bad) = 0
  simpa only [univ_inter,zero,lintegral_zero] using
    ((h.physicalStepLaw hb k) bad mb).2 univ MeasurableSet.univ

end Sampling

end CQL.Probability.VanishingBonuses
