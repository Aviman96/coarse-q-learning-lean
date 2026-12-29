module

public import CQL.Probability.CalendarProcess
public import CQL.Dynamics.SmoothFields
public import CQL.Core.Equilibrium
public import CQL.Welfare.Benchmark

/-! Appendix A.6, PDF p. 51. On one probability-one set every possible
valuation limit calibrates both the historical choice frequencies and the
payoff average actually recorded on each retained class. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace CQL.Probability

/-- Removing a Cesàro-vanishing innovation preserves a convergent predictable mean. -/
theorem calendar_average_of_center {u m : ℕ → ℝ} {l : ℝ}
    (hm : Tendsto m atTop (𝓝 l))
    (hz : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, (u j - m j)) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, u j) / n) atTop (𝓝 l) := by
  have avg : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, m j) / n) atTop (𝓝 l) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hm.cesaro
  simpa only [Finset.sum_sub_distrib, sub_div, sub_add_cancel, zero_add] using hz.add avg

/-- Adding the prior contribution to a numerator preserves its calendar limit. -/
theorem calendar_prior_ratio {f : ℕ → ℝ} {l : ℝ} (a χ : ℝ)
    (h : Tendsto (fun n : ℕ => f n / n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (a + f n) / (χ+n)) atTop (𝓝 l) := by
  apply calendar_prior_denominator χ
  simpa only [add_div, zero_add] using (tendsto_const_div_atTop_nhds_zero_nat a).add h

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

def SupportedPath (D : ObjectiveModel A S) (X : Draws Ω A S) (x : Ω) : Prop :=
  ∀ k, 0 < D.mass (X.menu k x) ∧ X.choice k x ∈ D.activeLabels ∧
    X.arm k x ∈ representatives D.classOf (X.menu k x) (X.choice k x)

def CalibratedAt (D : ObjectiveModel A S) (X : Draws Ω A S) (β : Sensitivity) (κ : Prior S)
    (x : Ω) (v : Valuation D.ActiveClass) : Prop :=
  IsSVE D.reducedTree β v ∧ v ∈ payoffBox D.reducedTree ∧
  Tendsto (fun k => retainedFrequency D κ X k x) atTop (𝓝 (propensity D.reducedTree β v)) ∧
  ∀ s : D.ActiveClass, 0 < propensity D.reducedTree β v s ∧
    Tendsto (fun k => visitsBefore (fun j => X.choice j x) k s.val) atTop atTop ∧
    Tendsto (fun k : ℕ => (visitsBefore (fun j => X.choice j x) k s.val : ℝ) / k)
      atTop (𝓝 (propensity D.reducedTree β v s)) ∧
    Tendsto (fun k : ℕ => recordedTotal D X s k x / k) atTop (𝓝 (rewardMass D.reducedTree β v s)) ∧
    Tendsto (fun k => recordedTotal D X s k x / (visitsBefore (fun j => X.choice j x) k s.val : ℝ))
      atTop (𝓝 (v s))

/-- One full-measure set works for every convergent valuation path and every possible limit. -/
theorem ObjectiveSampling.pathCalibration (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, SupportedPath D X x ∧ ∀ v : Valuation D.ActiveClass,
      Tendsto (fun k => retainedValue D X κ v₀ k x) atTop (𝓝 v) → CalibratedAt D X β κ x v := by
  filter_upwards [(h.calendarMartingales hm).2, h.activeBoundednessAndSampling hm,
    ae_all_iff.mpr h.menuMass_pos_ae, h.supportedArm] with x hz hs hmen horm
  refine ⟨fun k => ⟨hmen k,hs.1 k,horm k⟩, ?_⟩
  intro v hv
  let T := D.reducedTree
  let N (s : D.ActiveClass) (k : ℕ) : ℝ := visitsBefore (fun j => X.choice j x) k s.val
  let V := fun k => retainedValue D X κ v₀ k x
  let χ := priorMass (retainedPrior D κ)
  have counts (s : D.ActiveClass) :
      Tendsto (fun k : ℕ => N s k/k) atTop (𝓝 (propensity T β v s)) := by
    have ha := calendar_average_of_center ((contDiff_pi.mp (contDiff_propensity T β) s).continuous.tendsto v |>.comp hv)
      (u := fun j => choiceIndicator X j s.val x) (hz s).1.2.2.1
    simpa only [N, choiceIndicator, visitsBefore_eq_sum_indicator] using ha
  have rewards (s : D.ActiveClass) : Tendsto (fun k : ℕ => recordedTotal D X s k x/k)
      atTop (𝓝 (rewardMass T β v s)) :=
    calendar_average_of_center ((contDiff_pi.mp (contDiff_rewardMass T β) s).continuous.tendsto v |>.comp hv)
      (hz s).2.2.2.1
  have freq (s : D.ActiveClass) : Tendsto (fun k => retainedFrequency D κ X k x s)
      atTop (𝓝 (propensity T β v s)) := calendar_prior_ratio _ χ (counts s)
  have eqn (s : D.ActiveClass) : propensity T β v s * v s = rewardMass T β v s := by
    apply tendsto_nhds_unique ((freq s).mul (tendsto_pi_nhds.mp hv s))
    simpa only [retainedFrequency_mul_value] using calendar_prior_ratio (κ.val s.val * v₀ s.val) χ (rewards s)
  have fixed : IsSVE T β v := by
    funext s
    exact (eq_div_iff (propensity_pos T β v s).ne').mpr ((mul_comm _ _).trans (eqn s))
  refine ⟨fixed, (show v = assessment T β v from fixed).symm ▸ assessment_mem_payoffBox T β v,
    tendsto_pi_nhds.mpr freq, ?_⟩
  intro s
  refine ⟨propensity_pos T β v s, hs.2.2.2.1 s, counts s, rewards s, ?_⟩
  have hr := (rewards s).div (counts s) (propensity_pos T β v s).ne'
  have he : rewardMass T β v s / propensity T β v s = v s :=
    (congrFun (show v = assessment T β v from fixed) s).symm
  rw [he] at hr
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr hn.ne') _ _

/-- Summing the realized contributions gives the calendar average of all actually
recorded rewards. Its limit is the welfare of the limiting logit profile. -/
theorem ObjectiveSampling.totalRecordedAverage (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, ∀ v : Valuation D.ActiveClass, Tendsto (fun k => retainedValue D X κ v₀ k x) atTop (𝓝 v) →
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, reward X k x) / n) atTop
        (𝓝 (welfare D.reducedTree (logitProfile D.reducedTree.support β v))) := by
  filter_upwards [h.pathCalibration hm] with x hp v hv
  have coord := (hp.2 v hv).2.2.2
  have sumAt (k : ℕ) : (∑ s : D.ActiveClass, indicatedReward X k s.val x) = reward X k x := by
    let j : D.ActiveClass := ⟨X.choice k x,(hp.1 k).2.1⟩
    rw [Finset.sum_eq_single j]
    · simp [j,indicatedReward,choiceIndicator,visitIndicator]
    · intro s _ hs
      have he : X.choice k x ≠ s.val := fun e => hs (Subtype.ext e.symm)
      simp [indicatedReward,choiceIndicator,visitIndicator,he]
    · simp
  rw [welfare_eq_sum_profileRewardMass D.reducedTree (logitProfile D.reducedTree.support β v)]
  apply (tendsto_finsetSum Finset.univ (fun s _ => (coord s).2.2.2.1)).congr
  intro n
  change (∑ s : D.ActiveClass, (∑ k ∈ Finset.range n, indicatedReward X k s.val x) / n) = _
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [sumAt]

/-- The same conclusion holds relative to any measurable event and any path-dependent limit. -/
theorem ObjectiveSampling.eventCalibration (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (E : Set Ω) (_hE : MeasurableSet E) (L : Ω → Valuation D.ActiveClass)
    (hconv : ∀ᵐ x ∂P.restrict E, Tendsto (fun k => retainedValue D X κ v₀ k x) atTop (𝓝 (L x))) :
    ∀ᵐ x ∂P.restrict E, SupportedPath D X x ∧ CalibratedAt D X β κ x (L x) := by
  filter_upwards [ae_restrict_of_ae (h.pathCalibration hm),hconv] with x hp hx
  exact ⟨hp.1, hp.2 _ hx⟩

end CQL.Probability
