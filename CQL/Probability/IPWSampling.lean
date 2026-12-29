module

public import CQL.Probability.ObjectiveTransition
public import CQL.Probability.ObjectiveReward
public import CQL.Probability.FiniteConditionalIntegral
public import CQL.Probability.AdaptiveMoments
public import CQL.Probability.FrequencyLaw
public import CQL.Probability.IPWGains

/-!
# Physical sampling with estimated propensities

December 24, A.9. Only observed choices and raw rewards enter the two
recursions. The physical disintegration follows the A.11 sampling
calculation with the policy input replaced by (A.12). Totalizing the
estimate on labels of zero availability does not change any active
estimate. No normalization on discarded labels is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace CQL.Probability.IPW

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable (D : ObjectiveModel A S) (X : Draws Ω A S) (ℓ v₀ : Valuation S)

def estimate : ℕ → Ω → Valuation S
  | 0 => fun _ => ℓ
  | k+1 => fun x s => estimate k x s + fast k * (choiceIndicator X k s x - estimate k x s)

def denom (k : ℕ) (x : Ω) (s : S) : ℝ := max (estimate X ℓ k x s) (cutoff k)

def weight (k : ℕ) (x : Ω) (s : S) : ℝ := slow k / denom X ℓ k x s

def value : ℕ → Ω → Valuation S
  | 0 => fun _ => v₀
  | k+1 => fun x s => value k x s +
      weight X ℓ k x s * choiceIndicator X k s x * (reward X k x - value k x s)

omit [Fintype A] [Fintype S] in
theorem estimate_step (k : ℕ) (x : Ω) (s : S) :
    estimate X ℓ (k+1) x s = estimate X ℓ k x s +
      fast k * (choiceIndicator X k s x - estimate X ℓ k x s) := rfl

omit [Fintype A] [Fintype S] in
theorem value_step (k : ℕ) (x : Ω) (s : S) :
    value X ℓ v₀ (k+1) x s = value X ℓ v₀ k x s +
      slow k * choiceIndicator X k s x / max (estimate X ℓ k x s) (cutoff k) *
        (reward X k x - value X ℓ v₀ k x s) := by
  rw [← div_mul_eq_mul_div]
  rfl

omit [Fintype A] [Fintype S] in
theorem denom_pos (k : ℕ) (x : Ω) (s : S) : 0 < denom X ℓ k x s :=
  (cutoff_pos k).trans_le (le_max_right _ _)

omit [Fintype A] [Fintype S] in
theorem weight_bounds (k : ℕ) (x : Ω) (s : S) :
    0 < weight X ℓ k x s ∧ weight X ℓ k x s ≤ scale k :=
  ⟨div_pos (slow_pos k) (denom_pos X ℓ k x s),
    div_le_div_of_nonneg_left (slow_pos k).le (cutoff_pos k) (le_max_right _ _)⟩

variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]

/-- The maintained physical laws with the actual updated valuation. -/
structure Sampling (D : ObjectiveModel A S) (R : RewardLaws A) (X : Draws Ω A S)
    (P : Measure Ω) (β : Sensitivity) (ℓ v₀ : Valuation S) : Prop where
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
    (fun x => classLaw β (value X ℓ v₀ k x) ((X.menu k x).val.image D.classOf))
  implement : ∀ k, HasStepLaw P (afterClass X k) (X.arm k)
    (fun x => representativeLaw D (X.menu k x) (X.choice k x))
  freshReward : ∀ k a, Indep (information (X.potential k a)) (beforeReward X k) P

variable {D X ℓ v₀} {R : RewardLaws A} {P : Measure Ω} {β : Sensitivity} {M₂ : ℝ}

omit [Fintype S] [MeasurableSpace A] mΩ in
theorem history_measurable [MeasurableSingletonClass S] (D : ObjectiveModel A S)
    (X : Draws Ω A S) (ℓ v₀ : Valuation S) (k : ℕ) :
    Measurable[historyInfo (observed D X) k] (estimate X ℓ k) ∧
    Measurable[historyInfo (observed D X) k] (value X ℓ v₀ k) := by
  induction k with
  | zero => exact ⟨measurable_const, measurable_const⟩
  | succ k ih =>
    have h := historyInfo_eval (observed D X) (Nat.lt_succ_self k)
    have hc (s : S) : Measurable[historyInfo (observed D X) (k+1)] (choiceIndicator X k s) :=
      Measurable.ite (h.snd.fst (measurableSet_singleton s)) measurable_const measurable_const
    have hr : Measurable[historyInfo (observed D X) (k+1)] (reward X k) := h.snd.snd
    have hm := historyInfo_mono (observed D X) (Nat.le_succ k)
    let _ : MeasurableSpace Ω := historyInfo (observed D X) (k+1)
    have he (s : S) := (measurable_pi_apply s).comp (ih.1.mono hm le_rfl)
    have hv (s : S) := (measurable_pi_apply s).comp (ih.2.mono hm le_rfl)
    constructor
    · exact measurable_pi_iff.mpr fun s =>
        (he s).add (measurable_const.mul ((hc s).sub (he s)))
    · refine measurable_pi_iff.mpr fun s => ?_
      have hw : Measurable[historyInfo (observed D X) (k+1)] (fun x => weight X ℓ k x s) :=
        measurable_const.div ((he s).max measurable_const)
      exact (hv s).add ((hw.mul (hc s)).mul (hr.sub (hv s)))

omit [Fintype S] mΩ in
theorem weight_measurable [MeasurableSingletonClass S] (D : ObjectiveModel A S)
    (X : Draws Ω A S) (ℓ : Valuation S) (k : ℕ) (s : S) :
    Measurable[beforeMenu X k] (fun x => weight X ℓ k x s) :=
  by
    let _ : MeasurableSpace Ω := historyInfo (observed D X) k
    exact (measurable_const.div ((measurable_pi_iff.mp
      (history_measurable D X ℓ 0 k).1 s).max measurable_const)).mono
        (observedInfo_le_beforeMenu D X k) le_rfl

namespace Sampling

variable (h : Sampling D R X P β ℓ v₀)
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

/-- The conditional reward moments still hold before observing the reward. -/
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
theorem physicalStepLaw (k : ℕ) :
    HasStepLaw P (beforeMenu X k) (physical X k)
      (fun x => physicalStep D R β (value X ℓ v₀ k x)) := by
  let := h.armDiscrete
  let := h.classDiscrete
  let V := value X ℓ v₀ k
  have hV : Measurable[beforeMenu X k] V :=
    (history_measurable D X ℓ v₀ k).2.mono (observedInfo_le_beforeMenu D X k) le_rfl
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
theorem observedStepLaw (k : ℕ) :
    HasStepLaw P (historyInfo (observed D X) k) (observed D X k)
      (fun x => reducedStep D R β (value X ℓ v₀ k x)) := by
  let := h.classDiscrete
  have hO := (h.physicalStepLaw k).map (measurable_observe D)
  simp only [map_physicalStep_observe] at hO
  apply hO.of_le (observedInfo_le_beforeMenu D X k)
  intro B hB
  exact (Measure.measurable_coe hB).comp ((measurable_reducedStep D R β).comp
    ((history_measurable D X ℓ v₀ k).2))

/-- The probability of ever choosing a discarded label vanishes. -/
theorem activeChoices :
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
    ((h.physicalStepLaw k) bad mb).2 univ MeasurableSet.univ

end Sampling

end CQL.Probability.IPW
