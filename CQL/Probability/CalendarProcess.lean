module

public import CQL.Probability.CalendarNoise
public import CQL.Core.Dynamics

/-! Appendix A.5, (A.10)–(A.11). The harmonic statistic uses only retained
prior mass even when the raw class type carries labels of zero availability. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

theorem ObjectiveSampling.calendarMartingales (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    (∀ s : D.ActiveClass,
      let γ := commonGain (retainedPrior D κ)
      Martingale (chronologicalSum (fun k x => γ k * choiceInnovation D X β κ v₀ s k x)) h.filtration P ∧
      Martingale (chronologicalSum (fun k x => γ k * rewardInnovation D X β κ v₀ s k x)) h.filtration P) ∧
    ∀ᵐ x ∂P, ∀ s : D.ActiveClass,
      CalendarLimits (priorMass (retainedPrior D κ)) (fun k => choiceInnovation D X β κ v₀ s k x) ∧
      CalendarLimits (priorMass (retainedPrior D κ)) (fun k => rewardInnovation D X β κ v₀ s k x) := by
  let := D.reducedSupport.nonempty_class
  let U := choiceInnovation D X β κ v₀
  let V := rewardInnovation D X β κ v₀
  let χ := priorMass (retainedPrior D κ)
  have hχ : 0 ≤ χ := (priorMass_pos _).le
  have bounds (s : D.ActiveClass) (k : ℕ) :
      (∫ x, U s k x ^ 2 ∂P) ≤ 1+M₂ ∧ (∫ x, V s k x ^ 2 ∂P) ≤ 1+M₂ := by
    obtain ⟨hi,hb⟩ := h.calendarEnergy_bound hm k
    have htotal : (∫ x, calendarEnergy D X β κ v₀ k x ∂P) ≤ 1+M₂ := by
      rw [← integral_condExp (h.filtration.le k)]
      simpa using integral_mono_ae integrable_condExp (integrable_const (1+M₂)) hb
    have hcoord (x : Ω) : (U s k x)^2 + (V s k x)^2 ≤ calendarEnergy D X β κ v₀ k x :=
      Finset.single_le_sum (f := fun i => (U i k x)^2+(V i k x)^2)
        (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ s)
    exact ⟨(integral_mono (h.choiceInnovation_moments k s).2.1.integrable_sq hi
      (fun x => (le_add_of_nonneg_right (sq_nonneg _)).trans (hcoord x))).trans htotal,
      (integral_mono (h.rewardInnovation_moments hm k s).2.1.integrable_sq hi
      (fun x => (le_add_of_nonneg_left (sq_nonneg _)).trans (hcoord x))).trans htotal⟩
  have chi (s : D.ActiveClass) := h.choiceInnovation_moments (s := s)
  have rew (s : D.ActiveClass) := h.rewardInnovation_moments hm (s := s)
  constructor
  · intro s
    exact ⟨(shifted_calendar_martingale χ hχ (fun k => (chi s k).1) (fun k => (chi s k).2.1)
      (fun k => (chi s k).2.2.1) (fun k => (bounds s k).1)).1,
      (shifted_calendar_martingale χ hχ (fun k => (rew s k).1) (fun k => (rew s k).2.1)
      (fun k => (rew s k).2.2.1) (fun k => (bounds s k).2)).1⟩
  · rw [ae_all_iff]
    intro s
    exact (ae_calendarLimits χ hχ (fun k => (chi s k).1) (fun k => (chi s k).2.1)
      (fun k => (chi s k).2.2.1) (fun k => (bounds s k).1)).and
      (ae_calendarLimits χ hχ (fun k => (rew s k).1) (fun k => (rew s k).2.1)
      (fun k => (rew s k).2.2.1) (fun k => (bounds s k).2))

/-- Both actual prior-clock partial sums are square integrable at every finite date. -/
theorem ObjectiveSampling.calendarSums_memLp (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (s : D.ActiveClass) (n : ℕ) :
    let γ := commonGain (retainedPrior D κ)
    MemLp (chronologicalSum (fun k x => γ k * choiceInnovation D X β κ v₀ s k x) n) 2 P ∧
    MemLp (chronologicalSum (fun k x => γ k * rewardInnovation D X β κ v₀ s k x) n) 2 P :=
  ⟨chronologicalSum_memLp (fun k => (h.choiceInnovation_moments k s).2.1.const_smul (commonGain (retainedPrior D κ) k)) n,
   chronologicalSum_memLp (fun k => (h.rewardInnovation_moments hm k s).2.1.const_smul (commonGain (retainedPrior D κ) k)) n⟩

def recordedTotal (D : ObjectiveModel A S) (X : Draws Ω A S) (s : D.ActiveClass) (n : ℕ) (x : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, indicatedReward X k s.val x

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
theorem retainedFrequency_mul_value (D : ObjectiveModel A S) (X : Draws Ω A S) (κ : Prior S)
    (v₀ : Valuation S) (k : ℕ) (x : Ω) (s : D.ActiveClass) :
    retainedFrequency D κ X k x s * retainedValue D X κ v₀ k x s =
    (κ.val s.val * v₀ s.val + recordedTotal D X s k x) / (priorMass (retainedPrior D κ) + k) := by
  rw [retainedFrequency, div_mul_eq_mul_div, mul_comm]
  exact congrArg (fun r : ℝ => r / _) (learningValuation_mul_weight κ v₀
    (fun j => X.choice j x) (fun j => reward X j x) k s.val)

private theorem ratio_step (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    (a+b)/(t+1)-a/t = 1/(t+1)*(b-a/t) := by
  field_simp [ht.ne', (add_pos ht one_pos).ne']
  ring

omit [MeasurableSpace A] [MeasurableSpace S] mΩ in
/-- The paired sufficient-statistic recursion holds for every realized sequence. -/
theorem calendarDecomposition (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S)
    (v₀ : Valuation S) (x : Ω) (k : ℕ) :
    let V := fun j => retainedValue D X κ v₀ j x
    let F := fun j => retainedFrequency D κ X j x
    let w := fun j => (F j,F j * V j)
    let u := (fun s => choiceInnovation D X β κ v₀ s k x, fun s => rewardInnovation D X β κ v₀ s k x)
    w (k+1) - w k = commonGain (retainedPrior D κ) k • (sufficientDrift D.reducedTree β (w k) + u) := by
  let := D.reducedSupport.nonempty_class
  let V := fun j => retainedValue D X κ v₀ j x
  let F := fun j => retainedFrequency D κ X j x
  have hp : F k ∈ positiveFrequencyDomain D.ActiveClass :=
    mem_positiveFrequencyDomain.mpr fun s => div_pos (prior_add_visitsBefore_pos κ _ _ _) (priorMass_add_time_pos _ _)
  dsimp only
  rw [sufficientDrift_at_weightedValuation _ _ _ hp]
  apply Prod.ext
  · ext s
    simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      choiceInnovation]
    rw [show propensity D.reducedTree β (retainedValue D X κ v₀ k x) s - retainedFrequency D κ X k x s +
          (choiceIndicator X k s.val x - propensity D.reducedTree β (retainedValue D X κ v₀ k x) s) =
        choiceIndicator X k s.val x - retainedFrequency D κ X k x s by ring]
    simp only [retainedFrequency, commonGain, Nat.cast_add_one, visitsBefore_succ, ← add_assoc]
    exact ratio_step _ _ (priorMass_add_time_pos (retainedPrior D κ) k)
  · ext s
    simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.mul_apply,
      smul_eq_mul, rewardInnovation]
    rw [show rewardMass D.reducedTree β (retainedValue D X κ v₀ k x) s -
          retainedFrequency D κ X k x s * retainedValue D X κ v₀ k x s +
          (indicatedReward X k s.val x - rewardMass D.reducedTree β (retainedValue D X κ v₀ k x) s) =
        indicatedReward X k s.val x - retainedFrequency D κ X k x s * retainedValue D X κ v₀ k x s by ring]
    simp only [retainedFrequency_mul_value, commonGain, Nat.cast_add_one, recordedTotal, Finset.sum_range_succ, ← add_assoc]
    exact ratio_step _ _ (priorMass_add_time_pos (retainedPrior D κ) k)

end CQL.Probability
