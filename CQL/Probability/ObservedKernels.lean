module

public import CQL.Probability.ObjectiveReward

/-!
# Objective and observed one-period kernels

Appendix A, lines 143–159 (physical PDF page 48). Both kernels depend on
the full observed prefix through its harmonic valuation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace CQL.Probability

variable {A S : Type*} [Fintype A] [DecidableEq A] [DecidableEq S]
variable (D : ObjectiveModel A S) (R : RewardLaws A)

theorem rawMenuMass_mul_mixture (w : Finset S) (s : S) (B : Set ℝ) :
    ENNReal.ofReal (rawMenuMass D w) * mixture D R w s B =
    ∑ p : PhysicalMenu A with p.val.image D.classOf = w, ENNReal.ofReal (D.mass p) *
      ∑ a ∈ representatives D.classOf p s, ENNReal.ofReal (D.implementation.weight p s a) * R.law a B := by
  unfold mixture
  simp only [sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : rawMenuMass D w = 0
  · have hle : D.mass p ≤ rawMenuMass D w :=
      Finset.single_le_sum (fun q _ => D.mass_nonneg q) hp
    have hp0 := le_antisymm (hle.trans_eq h) (D.mass_nonneg p)
    simp [h, hp0]
  · refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (rawMenuMass_nonneg D w), show rawMenuMass D w * (D.mass p / rawMenuMass D w) = D.mass p by field_simp]

variable [Fintype S] [MeasurableSpace A] [MeasurableSpace S]

theorem physicalStep_apply (β : Sensitivity) (v : Valuation S)
    {B : Set (ObjectiveObservation A S)} (hB : MeasurableSet B) :
    physicalStep D R β v B =
    ∑ p : PhysicalMenu A, ∑ s : S, ∑ a ∈ representatives D.classOf p s,
      ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) s * D.implementation.weight p s a) *
        R.law a ((fun r => (p,s,a,r)) ⁻¹' B) := by
  have hm (p : PhysicalMenu A) (s : S) (a : A) : Measurable (fun r : ℝ => (p, s, a, r)) := by fun_prop
  simp [physicalStep, sum_apply, smul_apply, smul_eq_mul, Measure.map_apply (hm _ _ _) hB]

omit [DecidableEq S] [Fintype S] in
private theorem measurable_tag (w : Finset S) (s : S) :
    Measurable (fun r : ℝ => (w, s, r)) := by fun_prop

omit [MeasurableSpace A] in
theorem reducedStep_apply (β : Sensitivity) (v : Valuation S)
    {B : Set (Observation S)} (hB : MeasurableSet B) :
    reducedStep D R β v B =
    ∑ w : Finset S, ∑ s : S, ENNReal.ofReal (rawMenuMass D w * logit β v w s) *
      mixture D R w s ((fun r => (w,s,r)) ⁻¹' B) := by
  simp [reducedStep, sum_apply, smul_apply, smul_eq_mul, Measure.map_apply (measurable_tag _ _) hB]

omit [Fintype S] in
theorem measurable_observe : Measurable (observe D) :=
  (Measurable.of_discrete (f := fun p : PhysicalMenu A => p.val.image D.classOf) |>.comp measurable_fst).prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd.snd)

theorem map_physicalStep_observe (β : Sensitivity) (v : Valuation S) :
    (physicalStep D R β v).map (observe D) = reducedStep D R β v := by
  ext B hB
  rw [Measure.map_apply (measurable_observe D) hB, physicalStep_apply D R _ _ (measurable_observe D hB),
    reducedStep_apply D R _ _ hB]
  rw [← Finset.sum_fiberwise Finset.univ (fun p : PhysicalMenu A => p.val.image D.classOf)
    (fun p : PhysicalMenu A => ∑ s : S, ∑ a ∈ representatives D.classOf p s,
      ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) s * D.implementation.weight p s a) *
      R.law a ((fun r => (p,s,a,r)) ⁻¹' ((observe D) ⁻¹' B)))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.ofReal_mul (rawMenuMass_nonneg D w), mul_comm (ENNReal.ofReal (rawMenuMass D w)),
    mul_assoc, rawMenuMass_mul_mixture D R, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := (Finset.mem_filter.mp hp).2
  change (∑ a ∈ representatives D.classOf p s, _ * R.law a ((fun r => (p.val.image D.classOf,s,r)) ⁻¹' B)) = _
  simp only [h, ENNReal.ofReal_mul (mul_nonneg (D.mass_nonneg p) (logit_nonneg β v _ s)),
    ENNReal.ofReal_mul (D.mass_nonneg p), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ac_rfl

theorem physicalStep_probability (β : Sensitivity) (v : Valuation S) :
    IsProbabilityMeasure (physicalStep D R β v) := by
  let (a : A) := R.probability a
  constructor
  rw [physicalStep_apply D R _ _ MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, mul_one]
  calc
    _ = ∑ p : PhysicalMenu A, ∑ s : S, ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) s) := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ∈ p.val.image D.classOf
      · simp_rw [ENNReal.ofReal_mul (mul_nonneg (D.mass_nonneg p) (logit_nonneg _ _ _ _)),
          ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun a _ => D.implementation.nonneg p s a),
          D.implementation.sum_one p s hs, ENNReal.ofReal_one, mul_one]
      · simp [logit_of_notMem β v hs]
    _ = 1 := by
      have row (p : PhysicalMenu A) := sum_logit_univ β v (p.property.image D.classOf)
      simp_rw [ENNReal.ofReal_mul (D.mass_nonneg _), ← Finset.mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg (fun s _ => logit_nonneg β v _ s),
        row,
        ENNReal.ofReal_one, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => D.mass_nonneg p), D.sum_mass, ENNReal.ofReal_one]

variable [MeasurableSingletonClass S]

omit [Fintype S] in
theorem measurable_valueAtHistory (κ : Prior S) (v₀ : Valuation S) (k : ℕ) :
    Measurable (valueAtHistory κ v₀ (k := k)) := by
  refine measurable_pi_iff.mpr fun s => ?_
  let c (h : Fin k → Observation S) (j : ℕ) := if hj : j < k then (h ⟨j,hj⟩).2.1 else s
  let r (h : Fin k → Observation S) (j : ℕ) := if hj : j < k then (h ⟨j,hj⟩).2.2 else 0
  have hc (j : ℕ) : Measurable (fun h => c h j) := by
    by_cases hj : j < k
    · simpa [c, hj] using (measurable_pi_apply (X := fun _ : Fin k => Observation S) ⟨j,hj⟩).snd.fst
    · simp [c, hj]
  have hr (j : ℕ) : Measurable (fun h => r h j) := by
    by_cases hj : j < k
    · simpa [r, hj] using (measurable_pi_apply (X := fun _ : Fin k => Observation S) ⟨j,hj⟩).snd.snd
    · simp [r, hj]
  have hi (j : ℕ) : Measurable (fun h => visitIndicator (c h) j s) :=
    Measurable.ite ((hc j) (measurableSet_singleton s)) measurable_const measurable_const
  change Measurable (fun h => learningValuation κ v₀ (c h) (r h) k s)
  simp_rw [learningValuation_eq_sampleAverage, visitsBefore_eq_sum_indicator]
  fun_prop

omit [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
@[fun_prop] theorem measurable_logit (β : Sensitivity) (w : Finset S) (s : S) :
    Measurable (fun v : Valuation S => logit β v w s) := by
  by_cases hs : s ∈ w
  · simp only [logit_of_mem _ _ hs, logitDenom]
    fun_prop
  · simp [hs]

omit [MeasurableSingletonClass S] in
theorem measurable_physicalStep (β : Sensitivity) : Measurable (physicalStep D R β) := by
  unfold physicalStep
  fun_prop

omit [MeasurableSpace A] [MeasurableSingletonClass S] in
theorem measurable_reducedStep (β : Sensitivity) : Measurable (reducedStep D R β) := by
  unfold reducedStep
  fun_prop

/-- The two separately specified period laws and their equality after observing. -/
theorem historyKernels (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) (k : ℕ) :
    ∃ L : Kernel (Fin k → Observation S) (ObjectiveObservation A S),
    ∃ K : Kernel (Fin k → Observation S) (Observation S),
      IsMarkovKernel L ∧ IsMarkovKernel K ∧
      (∀ h, L h = physicalStep D R β (valueAtHistory κ v₀ h)) ∧
      (∀ h, K h = reducedStep D R β (valueAtHistory κ v₀ h)) ∧
      ∀ h, (L h).map (observe D) = K h := by
  let L : Kernel (Fin k → Observation S) (ObjectiveObservation A S) :=
    ⟨_, (measurable_physicalStep D R β).comp (measurable_valueAtHistory κ v₀ k)⟩
  let K : Kernel (Fin k → Observation S) (Observation S) :=
    ⟨_, (measurable_reducedStep D R β).comp (measurable_valueAtHistory κ v₀ k)⟩
  refine ⟨L, K, ⟨fun h => physicalStep_probability D R β _⟩, ⟨fun h => ?_⟩, fun _ => rfl, fun _ => rfl,
    fun h => map_physicalStep_observe D R β _⟩
  change IsProbabilityMeasure (reducedStep D R β _)
  rw [← map_physicalStep_observe D R β]
  let := physicalStep_probability D R β (valueAtHistory κ v₀ h)
  constructor
  rw [Measure.map_apply (measurable_observe D) MeasurableSet.univ, Set.preimage_univ, measure_univ]

end CQL.Probability
