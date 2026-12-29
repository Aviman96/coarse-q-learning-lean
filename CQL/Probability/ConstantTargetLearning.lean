module

public import CQL.Probability.CalendarCalibration
public import CQL.Dynamics.ConstantTargets

/-! Appendix A.8, PDF p. 52. For a constant assessment, center each class
reward contribution by its constant target times the actual choice indicator.
Historical frequencies stay away from zero by A.4. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace CQL.Probability

private theorem tendsto_of_weighted_difference {w f : ℕ → ℝ} {b c : ℝ}
    (hb : 0 < b) (hw : ∀ᶠ n in atTop, b ≤ w n)
    (hf : Tendsto (fun n => w n * (f n-c)) atTop (𝓝 0)) : Tendsto f atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hw, Metric.tendsto_nhds.mp hf (ε*b) (mul_pos hε hb)] with n hn h
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (hb.trans_le hn)] at h
  rw [Real.dist_eq]
  exact (mul_lt_mul_iff_right₀ hb).mp ((mul_le_mul_of_nonneg_right hn (abs_nonneg _)).trans_lt
    (h.trans_eq (mul_comm _ _)))

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

def ConvergesTo (D : ObjectiveModel A S) (X : Draws Ω A S) (P : Measure Ω)
    (β : Sensitivity) (κ : Prior S) (v₀ : Valuation S) (c : Valuation D.ActiveClass) : Prop :=
  ∀ᵐ x ∂P, Tendsto (fun k => (retainedValue D X κ v₀ k x,retainedFrequency D κ X k x))
    atTop (𝓝 (c,propensity D.reducedTree β c))

/-- A constant conditional target gives convergence of actual harmonic learning even
when the class propensities and the individual implemented reward means vary over time. -/
theorem ObjectiveSampling.constantTarget (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (c : Valuation D.ActiveClass) (hc : ∀ v, assessment D.reducedTree β v = c) :
    ConvergesTo D X P β κ v₀ c := by
  let := D.reducedSupport.nonempty_class
  filter_upwards [(h.calendarMartingales hm).2, h.activeBoundednessAndSampling hm, h.pathCalibration hm] with x hz hA hcal
  let F := fun k => retainedFrequency D κ X k x
  let V := fun k => retainedValue D X κ v₀ k x
  let χ := priorMass (retainedPrior D κ)
  let m := fun k => minimumCoordinate D.reducedSupport.nonempty_class (F k)
  let b := liminf m atTop / 2
  have hp (n : ℕ) (s : D.ActiveClass) : 0 < F n s :=
    div_pos (prior_add_visitsBefore_pos κ _ n _) (priorMass_add_time_pos _ n)
  have hmpos : 0 < liminf m atTop := hA.2.2.1
  have hb : 0 < b := half_pos hmpos
  have hbound : atTop.IsBoundedUnder (· ≥ ·) m := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ m n
    exact .of_forall fun n => Finset.le_inf' Finset.univ_nonempty (F n) (fun s _ => (hp n s).le)
  have hlow : ∀ᶠ n in atTop, b < m n := eventually_lt_of_lt_liminf (half_lt_self hmpos) hbound
  have mass (n : ℕ) (s : D.ActiveClass) :
      rewardMass D.reducedTree β (V n) s = c s * propensity D.reducedTree β (V n) s :=
    (div_eq_iff (propensity_pos _ _ _ _).ne').mp (congrFun (hc (V n)) s)
  have hv : Tendsto V atTop (𝓝 c) := by
    apply tendsto_pi_nhds.mpr
    intro s
    apply tendsto_of_weighted_difference (w := fun n => F n s) hb
      (hlow.mono fun n hn => hn.le.trans (Finset.inf'_le (F n) (Finset.mem_univ s)))
    let U := fun j => choiceInnovation D X β κ v₀ s j x
    let W := fun j => rewardInnovation D X β κ v₀ s j x
    have total (n : ℕ) : (∑ j ∈ Finset.range n, W j) - c s * (∑ j ∈ Finset.range n, U j) =
        recordedTotal D X s n x - c s * (visitsBefore (fun j => X.choice j x) n s.val : ℝ) := by
      rw [recordedTotal, visitsBefore_eq_sum_indicator]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change indicatedReward X j s.val x - rewardMass D.reducedTree β (V j) s -
        c s * (choiceIndicator X j s.val x - propensity D.reducedTree β (V j) s) =
        indicatedReward X j s.val x - c s * choiceIndicator X j s.val x
      rw [mass]
      ring
    have ht := calendar_prior_denominator χ (tendsto_const_div_atTop_nhds_zero_nat (κ.val s.val * (v₀ s.val-c s)))
    have hW := (hz s).2.2.2.2
    have hU := (hz s).1.2.2.2
    have lim := (ht.add hW).sub (hU.const_mul (c s))
    simp only [mul_zero, add_zero, sub_zero] at lim
    apply lim.congr fun n => ?_
    change κ.val s.val * (v₀ s.val-c s) / (χ+n) + (∑ j ∈ Finset.range n, W j) / (χ+n) -
      c s * ((∑ j ∈ Finset.range n, U j) / (χ+n)) = F n s * (V n s-c s)
    calc
      _ = (κ.val s.val * (v₀ s.val-c s) + ((∑ j ∈ Finset.range n, W j) - c s * (∑ j ∈ Finset.range n, U j))) / (χ+n) := by ring
      _ = _ := by
        rw [total, mul_sub (F n s), show F n s * V n s = _ from retainedFrequency_mul_value D X κ v₀ n x s]
        unfold F retainedFrequency χ
        ring
  exact hv.prodMk_nhds (hcal.2 c hv).2.2.1

theorem ObjectiveSampling.pureExploration (h : ObjectiveSampling D R X P 0 κ v₀) (hm : RewardMoments D R M₂) :
    let T := D.reducedTree
    let c := fun s => (∑ w ∈ menusFor T.support s, T.parameters.mass w / (w.val.card : ℝ) * payoff0 T w.val s) /
      (∑ w ∈ menusFor T.support s, T.parameters.mass w / (w.val.card : ℝ))
    ConvergesTo D X P 0 κ v₀ c := h.constantTarget hm _ (pureExploration_stable _).1

omit [IsProbabilityMeasure P] in
theorem finest_learning (D : ObjectiveModel A S) (hρ : Function.Injective D.classOf) :
    ∃ c : Valuation D.ActiveClass, (∀ s : D.ActiveClass, ∃! a : A, D.classOf a = s.val ∧ c s = D.mean a) ∧
      ∀ β : Sensitivity, IsProbabilityMeasure P → RewardMoments D R M₂ → ObjectiveSampling D R X P β κ v₀ → ConvergesTo D X P β κ v₀ c := by
  obtain ⟨c,hc,ht⟩ := D.exists_finest_constantTarget hρ
  exact ⟨c,hc,fun β _ hm h => h.constantTarget hm c (ht β)⟩

theorem ObjectiveSampling.fullAvailability (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (ha : mass0 D.reducedTree Finset.univ = 1) :
    ConvergesTo D X P β κ v₀ (payoff0 D.reducedTree Finset.univ) :=
  h.constantTarget hm _ (assessment_of_full_availability _ ha β)

theorem ObjectiveSampling.homogeneous (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (c : Valuation S) (ha : ∀ a, D.mean a = c (D.classOf a)) :
    ConvergesTo D X P β κ v₀ (D.restrictValuation c) :=
  h.constantTarget hm _ (fun v => D.assessment_of_homogeneous c ha β v)

end CQL.Probability
