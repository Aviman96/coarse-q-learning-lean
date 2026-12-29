module

public import CQL.Probability.ObservedInformation
public import CQL.Probability.StepLaw

/-!
# One actual objective period given its past

Appendix A, lines 143–159 and 217–227 (physical PDF pages 48–49).
We condition successively on the fresh reward of the selected alternative,
the stationary implementation row, the menu-dependent logit, and the
fresh physical menu.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S]
variable (D : ObjectiveModel A S) (R : RewardLaws A)

omit [Fintype S] [MeasurableSpace S] [MeasurableSpace A] in
theorem physicalMenuLaw_singleton (p : PhysicalMenu A) :
    physicalMenuLaw D {p} = ENNReal.ofReal (D.mass p) := by
  simp [physicalMenuLaw, sum_apply, smul_apply, Set.indicator, smul_eq_mul,
    mul_ite]

omit [MeasurableSpace A] in
theorem classLaw_singleton [MeasurableSingletonClass S] (β : Sensitivity) (v : Valuation S)
    (w : Finset S) (s : S) : classLaw β v w {s} = ENNReal.ofReal (logit β v w s) := by
  simp [classLaw, sum_apply, smul_apply, Set.indicator, smul_eq_mul, mul_ite]

omit [Fintype S] [MeasurableSpace S] in
theorem representativeLaw_singleton [MeasurableSingletonClass A] (p : PhysicalMenu A) (s : S) (a : A) :
    representativeLaw D p s {a} = ENNReal.ofReal (D.implementation.weight p s a) := by
  by_cases ha : a ∈ representatives D.classOf p s
  · simp [representativeLaw, sum_apply, smul_apply, Set.indicator, smul_eq_mul, mul_ite, ha]
  · simp [representativeLaw, sum_apply, smul_apply, Set.indicator, smul_eq_mul, mul_ite, ha,
      D.implementation.zero_of_notMem p s a ha]

omit [MeasurableSpace A] [MeasurableSpace S] in
theorem reducedMenuLaw_singleton (w : Finset S) :
    reducedMenuLaw D {w} = ENNReal.ofReal (rawMenuMass D w) := by
  simp [reducedMenuLaw, sum_apply, smul_apply, Set.indicator, smul_eq_mul, mul_ite]

/-- Conditional distribution of the objectively tagged period after choosing the class. -/
def implementedPeriod (p : PhysicalMenu A) (s : S) : Measure (ObjectiveObservation A S) :=
  ∑ a : A, ENNReal.ofReal (D.implementation.weight p s a) •
    (R.law a).map (fun r => (p,s,a,r))

/-- Conditional distribution of the objectively tagged period after drawing the menu. -/
def menuPeriod (β : Sensitivity) (v : Valuation S) (p : PhysicalMenu A) : Measure (ObjectiveObservation A S) :=
  ∑ s : S, ENNReal.ofReal (logit β v (p.val.image D.classOf) s) • implementedPeriod D R p s

theorem physicalStep_rows (β : Sensitivity) (v : Valuation S) :
    physicalStep D R β v = ∑ p : PhysicalMenu A, ENNReal.ofReal (D.mass p) • menuPeriod D R β v p := by
  unfold physicalStep menuPeriod implementedPeriod
  simp only [Finset.smul_sum, smul_smul, ENNReal.ofReal_mul (logit_nonneg β v _ _),
    ENNReal.ofReal_mul (D.mass_nonneg _), mul_assoc]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
  exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
    simp [D.implementation.zero_of_notMem p s a ha]

variable [mΩ : MeasurableSpace Ω] {D R} {X : Draws Ω A S} {P : Measure Ω}
variable {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S}
variable (h : ObjectiveSampling D R X P β κ v₀)
include h

theorem ObjectiveSampling.potentialStepLaw (k : ℕ) (a : A) :
    HasStepLaw P (beforeReward X k) (X.potential k a) (fun _ => R.law a) := by
  intro B hB
  refine ⟨measurable_const, fun H hH => ?_⟩
  rw [setLIntegral_const, inter_comm, (h.freshReward k a |>.indepSet_of_measurableSet
    ((comap_measurable _) hB) hH).measure_inter_eq_mul]
  rw [← Measure.map_apply (h.potentialMeasurable k a) hB, (h.potentialLaw k a).map_eq]

theorem ObjectiveSampling.selectedRewardLaw (k : ℕ) :
    HasStepLaw P (beforeReward X k) (reward X k) (fun x => R.law (X.arm k x)) := by
  let := h.armDiscrete
  exact HasStepLaw.selectFinite (h.beforeReward_le k) (armKnown X k) (h.potentialStepLaw k)

theorem ObjectiveSampling.physicalStepLaw (k : ℕ) :
    HasStepLaw P (beforeMenu X k) (physical X k)
      (fun x => physicalStep D R β (valueAtHistory κ v₀ (past (observed D X) k x))) := by
  let := h.armDiscrete
  let := h.classDiscrete
  let V (x : Ω) := valueAtHistory κ v₀ (past (observed D X) k x)
  have hV : Measurable[beforeMenu X k] V :=
    ((measurable_valueAtHistory κ v₀ k).comp (comap_measurable _)).mono
      (observedInfo_le_beforeMenu D X k) le_rfl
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
  have hM := HasStepLaw.eliminateFinite (h.beforeMenu_le k) (h.menuMeasurable k) (h.drawMenu k)
    (K := fun p x => menuPeriod D R β (V x) p) (fun p B hB => ?_) hC
  · simpa only [physicalMenuLaw_singleton, physicalStep_rows] using hM
  · unfold menuPeriod
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.measurable_fun_sum _ fun s _ => (((measurable_logit β _ s).comp hV).ennreal_ofReal).mul
      measurable_const

theorem ObjectiveSampling.observedStepLaw (k : ℕ) :
    HasStepLaw P (historyInfo (observed D X) k) (observed D X k)
      (fun x => reducedStep D R β (valueAtHistory κ v₀ (past (observed D X) k x))) := by
  let := h.classDiscrete
  have hO := (h.physicalStepLaw k).map (measurable_observe D)
  simp only [map_physicalStep_observe] at hO
  apply hO.of_le (observedInfo_le_beforeMenu D X k)
  intro B hB
  exact (Measure.measurable_coe hB).comp ((measurable_reducedStep D R β).comp
    ((measurable_valueAtHistory κ v₀ k).comp (comap_measurable _)))

end CQL.Probability
