module

public import CQL.Core.HarmonicIdentities
public import CQL.Probability.HarmonicInterpolation
public import CQL.Welfare.Statistic

import Mathlib.Tactic.Linarith

/-!
# Realized welfare and the prior

24 December 2026, Main lines 1131–1147 and Appendix F.2 lines 6170–6176,
6200–6209 (physical PDF pp. 29, 107–108). Every realized observation
contributes to exactly one class. The finite accounting identities are
pathwise, with no bound on the signed payoffs. The probability-one transfer
uses compactness of the sampled joint states, without point convergence.
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace CQL
open CQL (realizedWelfare)

variable {S : Type*} [Fintype S]

theorem continuous_welfareStatistic : Continuous (welfareStatistic (S := S)) := by
  unfold welfareStatistic
  fun_prop

/-- Each observation in an arbitrary history enters the sum exactly once.
The identity includes the zero horizon. -/
theorem welfareStatistic_accounting [DecidableEq S] (κ : Prior S) (v₀ : Valuation S)
    (choice : ℕ → S) (r : ℕ → ℝ) (N : ℕ) :
    ((N : ℝ) + priorMass κ) *
        welfareStatistic (learningValuation κ v₀ choice r N, learningFrequency κ choice N) =
      (∑ s, κ.val s * v₀ s) + ∑ k ∈ Finset.range N, r k := by
  let : Nonempty S := ⟨choice 0⟩
  change ((N : ℝ) + priorMass κ) * (∑ s, learningStatistic κ v₀ choice r N s) = _
  simp only [learningStatistic_eq_rewardSum_div, ← Finset.sum_div]
  rw [add_comm (N : ℝ), mul_div_cancel₀ _ (priorMass_add_time_pos κ N).ne',
    Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_visitIndicator, one_mul]

/-- At a positive horizon, the average differs from H by the signed prior
correction. The initial reward contribution is denoted by `a`. -/
theorem realizedWelfare_prior_correction {r : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    {χ a H : ℝ} (h : ((N : ℝ) + χ) * H = a + ∑ k ∈ Finset.range N, r k) :
    realizedWelfare r N - H = (χ * H - a) / (N : ℝ) := by
  rw [realizedWelfare, div_sub' (Nat.cast_ne_zero.mpr hN.ne')]
  exact congrArg (fun t : ℝ => t / N) (by linarith)

/-- A bound on the statistic suffices, even if the rewards are unbounded. -/
theorem tendsto_realizedWelfare_sub {r H : ℕ → ℝ} {χ a B : ℝ}
    (h : ∀ n : ℕ, ((n : ℝ) + χ) * H n = a + ∑ k ∈ Finset.range n, r k)
    (hB : ∀ n, ‖H n‖ ≤ B) :
    Tendsto (fun n => realizedWelfare r n - H n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (‖χ‖ * B + ‖a‖))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [realizedWelfare_prior_correction hn (h n), norm_div, Real.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg χ)) _

namespace Probability

variable {A Ω : Type*} [Fintype A] [DecidableEq A] [DecidableEq S]
  {D : ObjectiveModel A S} {X : Draws Ω A S}

/-- The retained labels partition the physical rewards of an admissible prefix.
No restriction is imposed on the future choices. -/
theorem sum_recordedTotal {x : Ω} {N : ℕ} (hc : ∀ k < N, X.choice k x ∈ D.activeLabels) :
    (∑ s : D.ActiveClass, recordedTotal D X s N x) = ∑ k ∈ Finset.range N, reward X k x := by
  unfold recordedTotal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  let j : D.ActiveClass := ⟨X.choice k x, hc k (Finset.mem_range.mp hk)⟩
  rw [Finset.sum_eq_single j]
  · simp [j, indicatedReward, choiceIndicator, visitIndicator]
  · intro s _ hs
    have he : X.choice k x ≠ s.val := fun e => hs (Subtype.ext e.symm)
    simp [indicatedReward, choiceIndicator, visitIndicator, he]
  · simp

/-- Physical version of the accounting identity. Both prior terms count only
the retained classes, even when some raw labels have zero availability. -/
theorem retained_welfareStatistic_accounting (κ : Prior S) (v₀ : Valuation S)
    {x : Ω} {N : ℕ} (hc : ∀ k < N, X.choice k x ∈ D.activeLabels) :
    ((N : ℝ) + priorMass (retainedPrior D κ)) *
        welfareStatistic (jointObservationState D X κ v₀ x N) =
      (∑ s : D.ActiveClass, κ.val s.val * v₀ s.val) + ∑ k ∈ Finset.range N, reward X k x := by
  let := D.reducedSupport.nonempty_class
  simp only [welfareStatistic, jointObservationState, retainedFrequency_mul_value, ← Finset.sum_div]
  rw [add_comm (N : ℝ), mul_div_cancel₀ _ (priorMass_add_time_pos _ N).ne',
    Finset.sum_add_distrib, sum_recordedTotal hc]

variable [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {R : RewardLaws A} {P : Measure Ω} [IsProbabilityMeasure P]
  {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- The exact identity for all horizons and the disappearance of the prior hold
on one full-measure event for the fixed physical sampling model. -/
theorem ObjectiveSampling.welfareAccounting (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let r := fun k => reward X k x
      let z := jointObservationState D X κ v₀ x
      (∀ n : ℕ, ((n : ℝ) + priorMass (retainedPrior D κ)) * welfareStatistic (z n) =
        (∑ s : D.ActiveClass, κ.val s.val * v₀ s.val) + ∑ k ∈ Finset.range n, r k) ∧
      Tendsto (fun n => realizedWelfare r n - welfareStatistic (z n)) atTop (𝓝 0) := by
  filter_upwards [h.activeChoices, h.compact_joint_path hm] with x hc hp
  obtain ⟨K, hK, _, _, hz⟩ := hp
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_welfareStatistic.continuousOn
  have ha (n : ℕ) := retained_welfareStatistic_accounting κ v₀ (N := n) (fun k _ => hc k)
  exact ⟨ha, tendsto_realizedWelfare_sub ha (fun n => hB _ (hz n))⟩

end Probability
end CQL
