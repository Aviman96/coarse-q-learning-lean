module

public import CQL.Probability.RelabeledLearning
public import CQL.Probability.OnlineInnovations
import CQL.Equilibrium.Derivatives
import Mathlib.Tactic.Positivity

/-! Appendix G, physical pp. 105–106. Empirical statistics of the actual
implemented alternatives have the limiting physical choice probabilities.
Noisy rewards have the same empirical mean as the corresponding arm means. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace CQL.Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable {D : ObjectiveModel A S} {β : Sensitivity}

/-- Integrating any statistic of the actual implemented alternative, on the full physical menus. -/
def armExpectation (D : ObjectiveModel A S) (β : Sensitivity) (v : Valuation S) (f : A → ℝ) : ℝ :=
  ∑ p, D.mass p * ∑ s, logit β v (p.val.image D.classOf) s * physicalMean D.implementation f p s

variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

private theorem integral_arm (D : ObjectiveModel A S) (R : RewardLaws A) [MeasurableSingletonClass A]
    (β : Sensitivity) (v : Valuation S) (f : A → ℝ) :
    (∫ y : ObjectiveObservation A S, f y.2.2.1 ∂physicalStep D R β v) = armExpectation D β v f := by
  let G (y : ObjectiveObservation A S) := f y.2.2.1
  have hg : Measurable G := (Measurable.of_discrete (f:=f)).comp measurable_snd.snd.fst
  have tag (p : PhysicalMenu A) (s : S) (a : A) : Measurable (fun r : ℝ => (p,s,a,r)) := by fun_prop
  have hi (p : PhysicalMenu A) (s : S) (a : A) :
      Integrable G ((R.law a).map fun r => (p,s,a,r)) := by
    let := R.probability a
    rw [integrable_map_measure hg.aestronglyMeasurable (tag p s a).aemeasurable]
    exact integrable_const (μ:=R.law a) (f a)
  have row (p : PhysicalMenu A) (s : S) : Integrable G (∑ a ∈ representatives D.classOf p s,
      ENNReal.ofReal (D.mass p * logit β v (p.val.image D.classOf) s * D.implementation.weight p s a) •
      (R.law a).map fun r => (p,s,a,r)) :=
    integrable_finsetSum_measure.mpr fun a _ => (hi p s a).smul_measure ENNReal.ofReal_ne_top
  unfold physicalStep armExpectation
  rw [integral_finsetSum_measure (fun p _ => integrable_finsetSum_measure.mpr (fun s _ => row p s))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum_measure (fun s _ => row p s),Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum_measure (fun a _ => (hi p s a).smul_measure ENNReal.ofReal_ne_top)]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (D.mass_nonneg p)
    (logit_nonneg _ _ _ _)) (D.implementation.nonneg _ _ _)),smul_eq_mul]
  change (∑ a ∈ _, _ * ∫ y, G y ∂(R.law a).map (fun r => (p,s,a,r))) = _
  have e (a : A) : (∫ y, G y ∂(R.law a).map (fun r => (p,s,a,r))) = f a := by
    let := R.probability a
    rw [integral_map (tag p s a).aemeasurable hg.aestronglyMeasurable]
    change (∫ _ : ℝ, f a ∂R.law a) = f a
    simp
  simp_rw [e,physicalMean,Finset.mul_sum,mul_assoc]

omit [DecidableEq A] [MeasurableSpace A] in
private theorem arm_bound (f : A → ℝ) (a : A) : ‖f a‖ ≤ ∑ j, ‖f j‖ :=
  Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ a)

theorem ObjectiveSampling.arm_condExp (h : ObjectiveSampling D R X P β κ v₀) (k : ℕ) (f : A → ℝ) :
    P[fun x => f (X.arm k x) | beforeMenu X k] =ᵐ[P]
    fun x => armExpectation D β (pathValue X κ v₀ k x) f := by
  let := h.armDiscrete
  let G (y : ObjectiveObservation A S) := f y.2.2.1
  have hg : Measurable G := (Measurable.of_discrete (f:=f)).comp measurable_snd.snd.fst
  have hi : Integrable (G ∘ physical X k) P := Integrable.of_bound
    ((hg.comp (h.physicalMeasurable k)).aestronglyMeasurable) _ (.of_forall fun x => arm_bound f (X.arm k x))
  let V (x : Ω) := valueAtHistory κ v₀ (past (observed D X) k x)
  have he := (h.physicalStepLaw k).condExp_integral (Y:=physical X k) (L:=fun x => physicalStep D R β (V x))
    (h.beforeMenu_le k) (h.physicalMeasurable k) (fun x => physicalStep_probability D R β (V x)) hg hi
  refine he.trans (.of_forall fun x => ?_)
  change (∫ y : ObjectiveObservation A S, f y.2.2.1 ∂physicalStep D R β (V x)) = _
  rw [integral_arm]
  rw [show V x = _ by exact valueAtHistory_past κ v₀ (observed D X) k x]
  rfl

omit [MeasurableSpace A] [MeasurableSpace S] mΩ [IsProbabilityMeasure P] in
theorem armExpectation_tendsto {v : ℕ → Valuation S} {b : Valuation S}
    (hv : Tendsto (fun n => D.restrictValuation (v n)) atTop (𝓝 (D.restrictValuation b))) (f : A → ℝ) :
    Tendsto (fun n => armExpectation D β (v n) f) atTop (𝓝 (armExpectation D β b f)) := by
  unfold armExpectation
  apply tendsto_finsetSum
  intro p _
  by_cases hp : D.mass p = 0
  · simp [hp]
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum
  intro s _
  apply Filter.Tendsto.mul_const
  have pp := lt_of_le_of_ne (D.mass_nonneg p) (Ne.symm hp)
  by_cases hs : s ∈ p.val.image D.classOf
  · let i : D.ActiveClass := ⟨s,(D.mem_activeLabels s).mpr ⟨p,pp,hs⟩⟩
    have H := (hasFDerivAt_logit β (D.restrictValuation b) (D.classMenu p) i).continuousAt.tendsto.comp hv
    simpa only [Function.comp_def,D.logit_classMenu_of_pos β _ pp i,i] using H
  · simp [logit_of_notMem _ _ hs]

/-- Every bounded arm statistic retains the actual conditional randomization
and the learning path. The limit uses the same fixed equilibrium valuation
that appears in the original active learning statement. -/
theorem ObjectiveSampling.arm_average (h : ObjectiveSampling D R X P β κ v₀)
    (b : Valuation S) (hc : ConvergesTo D X P β κ v₀ (D.restrictValuation b)) (f : A → ℝ) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, f (X.arm k x)) / n)
      atTop (𝓝 (armExpectation D β b f)) := by
  let := h.armDiscrete
  let F := h.filtration
  let Y (k : ℕ) (x : Ω) := f (X.arm k x)
  let C := ∑ a, ‖f a‖
  have hy (k : ℕ) : Measurable[F (k+1)] (Y k) :=
    (Measurable.of_discrete (f:=f)).comp ((historyInfo_eval (physical X) (Nat.lt_succ_self k)).snd.snd.fst)
  have hyL (k : ℕ) : MemLp (Y k) 2 P := MemLp.of_bound
    ((hy k).mono (F.le _) le_rfl).aestronglyMeasurable C (.of_forall fun x => arm_bound f (X.arm k x))
  have hyM (k : ℕ) : P[(Y k)^2 | F k] ≤ᵐ[P] fun _ => C^2 := by
    have bound : (Y k)^2 ≤ᵐ[P] fun _ => C^2 := .of_forall fun x => by
      change Y k x ^ 2 ≤ C^2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (arm_bound f (X.arm k x)) 2
    exact (condExp_mono (m:=F k) (hyL k).integrable_sq (integrable_const _) bound).trans
      (.of_forall fun x => (congrFun (condExp_const (μ:=P) (F.le k) (C^2)) x).le)
  filter_upwards [hc,onlineInnovation_strongLaw F Y hy hyL hyM,ae_all_iff.mpr (fun n => h.arm_condExp n f)]
    with x hconv hnoise hmean
  have hproj := (continuous_fst.tendsto (D.restrictValuation b,propensity D.reducedTree β (D.restrictValuation b))).comp hconv
  have hv := armExpectation_tendsto (D:=D) (β:=β) (v:=fun n => pathValue X κ v₀ n x) (b:=b) hproj f
  have he : Tendsto (fun k => P[Y k | F k] x) atTop (𝓝 (armExpectation D β b f)) := hv.congr fun k => (hmean k).symm
  have hz := he.cesaro.add hnoise.2
  simp only [add_zero] at hz
  apply hz.congr
  intro n
  simp only [Pi.sub_apply,Finset.sum_sub_distrib,div_eq_inv_mul,mul_sub]
  ring

/-- The selected noisy payoff has primitive mean at the actual implemented
alternative, and its own calendar innovation vanishes. -/
theorem ObjectiveSampling.reward_arm_average (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (reward X k x-D.mean (X.arm k x))) / n)
      atTop (𝓝 0) := by
  let F : Filtration ℕ mΩ := ⟨beforeReward X, monotone_nat_of_le_succ (fun k =>
    (beforeReward_le_beforeMenu_succ X k).trans (beforeMenu_le_beforeReward X (k+1))),h.beforeReward_le⟩
  have hnext (k : ℕ) : Measurable[F (k+1)] (reward X k) :=
    (rewardKnownNext X k).mono (beforeMenu_le_beforeReward X (k+1)) le_rfl
  have hL (k : ℕ) : MemLp (reward X k) 2 P :=
    (memLp_two_iff_integrable_sq (h.rewardMeasurable k).aestronglyMeasurable).mpr (h.selectedRewardMoments hm k).1
  filter_upwards [onlineInnovation_strongLaw F (reward X) hnext hL (fun k => (h.selectedRewardMoments hm k).2.2),
    ae_all_iff.mpr (fun k => (h.selectedRewardMoments hm k).2.1)] with x he hh
  exact he.2.congr fun n => by simp only [Pi.sub_apply,show ∀ k, P[reward X k | F k] x = D.mean (X.arm k x) from hh]

end CQL.Probability
