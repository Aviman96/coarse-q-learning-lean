module

public import CQL.Probability.CalendarTail
public import CQL.Probability.LateEntry
public import CQL.Dynamics.JointStableCapture
public import CQL.Probability.ObjectiveVisitLaw

/-!
# Attainability and positive capture of stable joint equilibria

December 24, Main P2(i) and A.10, lines 582–585 and 2473–2551,
physical pp. 15 and 57–58. The convergence event concerns the physical
sequence of retained valuations and frequencies. Entry at any sufficiently
late deterministic date guarantees a conditional probability of at least
one half. The neighborhood and time threshold are chosen before the date.
-/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace CQL.Probability

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

omit [IsProbabilityMeasure P] in
theorem ObjectiveSampling.jointState_measurable (h : ObjectiveSampling D R X P β κ v₀) (n : ℕ) :
    Measurable[beforeMenu X n] (fun x => jointObservationState D X κ v₀ x n) := by
  let := h.classDiscrete
  have hv := ((measurable_valueAtHistory κ v₀ n).comp (comap_measurable (past (observed D X) n))).mono
    (observedInfo_le_beforeMenu D X n) le_rfl
  simp only [Function.comp_def, valueAtHistory_past] at hv
  refine Measurable.prodMk
    (@Measurable.of_eval Ω D.ActiveClass (fun _ => ℝ) (beforeMenu X n) _ _ (fun s => ?_))
    (@Measurable.of_eval Ω D.ActiveClass (fun _ => ℝ) (beforeMenu X n) _ _ (fun s => ?_))
  · exact (measurable_pi_apply (X := fun _ : S => ℝ) s.val).comp hv
  · have hc := (h.observedCount_measurable n s.val).mono (observedInfo_le_beforeMenu D X n) le_rfl
    exact (measurable_const.add ((measurable_of_countable (f := fun k : ℕ => (k : ℝ))).comp
      hc)).div_const _

omit [IsProbabilityMeasure P] in
theorem ObjectiveSampling.measurableSet_joint_limit (h : ObjectiveSampling D R X P β κ v₀)
    (p : Valuation D.ActiveClass × Valuation D.ActiveClass) :
    MeasurableSet {x | Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 p)} :=
  measurableSet_tendsto (𝓝 p) (f := fun n x => jointObservationState D X κ v₀ x n)
    (fun n => (h.jointState_measurable n).mono (h.beforeMenu_le n) le_rfl)

/-- Integrate against arbitrary before-menu events. A small-tail event
retains at least half the probability of each event forcing entry.
The two probability-one inputs can be imposed after this estimate. -/
theorem ObjectiveSampling.joint_capture_half (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) {p : Valuation D.ActiveClass × Valuation D.ActiveClass}
    (hp : p ∈ jointStateDomain D.ActiveClass)
    (hs : LocallyAsymptoticallyStable (jointStateDomain D.ActiveClass)
      (IsJointTrajectoryOn D.reducedTree β) p) :
    ∃ r > (0 : ℝ), ∀ᶠ n in atTop, ∀ E : Set Ω, MeasurableSet[beforeMenu X n] E →
      (∀ x ∈ E, dist (jointObservationState D X κ v₀ x n) p < r) →
      P.real E / 2 ≤ P.real (E ∩ {x | Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 p)}) := by
  let := D.reducedSupport.nonempty_class
  let M := harmonicMesh (retainedPrior D κ)
  obtain ⟨r,hr,η,hη,N,trap⟩ :=
    M.jointStableCapture D.reducedTree β hp hs (harmonicMesh_step_tendsto _)
  refine ⟨r,hr,?_⟩
  filter_upwards [h.cumulativeInnovation_tail_half hm hη, eventually_ge_atTop N] with n hn hN
  intro E hE hin
  apply (hn E hE).trans
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono_ae
  filter_upwards [h.activeChoices,h.cumulativeInnovation_converges hm] with x hx hlim
  rintro ⟨hxe,hnoise⟩
  refine ⟨hxe,trap n hN (jointObservationState D X κ v₀ x) (cumulativeInnovation D X β κ v₀ x)
    (fun k => ⟨mem_univ _,retainedFrequency_mem_simplex (κ := κ) hx k⟩) ?_
    (hin x hxe) hnoise hlim⟩
  intro k
  dsimp only [M]
  rw [harmonicMesh_step]
  exact calendarEuler D X β κ v₀ x k

/-- Turn the half-mass estimate on all subevents of entry into an
almost-sure bound for conditional probability on entry histories. -/
theorem conditional_half_of_inter {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {G B : Set Ω} (hG : MeasurableSet[H] G) (hB : MeasurableSet[mΩ] B)
    (h : ∀ F : Set Ω, MeasurableSet[H] F → F ⊆ G → P.real F / 2 ≤ P.real (F ∩ B)) :
    G.indicator (fun _ => (1/2 : ℝ)) ≤ᵐ[P] P[B.indicator (fun _ => (1 : ℝ)) | H] := by
  let Y := G.indicator (fun _ => (1/2 : ℝ))
  let Z := B.indicator (fun _ => (1 : ℝ))
  have hg : MeasurableSet[mΩ] G := hH G hG
  have hY : Integrable Y P := (integrable_const _).indicator hg
  have hZ : Integrable Z P := (integrable_const _).indicator hB
  have hYm : StronglyMeasurable[H] Y := stronglyMeasurable_const.indicator hG
  apply ae_le_of_ae_le_trim (hm := hH)
  refine ae_le_of_forall_setIntegral_le (hY.trim hH hYm)
    (integrable_condExp.trim hH stronglyMeasurable_condExp) ?_
  intro E hE _
  rw [← setIntegral_trim hH hYm hE, ← setIntegral_trim hH stronglyMeasurable_condExp hE,
    setIntegral_condExp hH hZ hE]
  unfold Y Z
  rw [setIntegral_indicator hg, setIntegral_indicator hB, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one_div]
  exact (h (E ∩ G) (hE.inter hG) inter_subset_right).trans
    (measureReal_mono (fun _ hx => ⟨hx.1.1,hx.2⟩))

theorem ObjectiveSampling.joint_capture_conditional (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) {p : Valuation D.ActiveClass × Valuation D.ActiveClass}
    (hp : p ∈ jointStateDomain D.ActiveClass)
    (hs : LocallyAsymptoticallyStable (jointStateDomain D.ActiveClass)
      (IsJointTrajectoryOn D.reducedTree β) p) :
    let B := {x | Tendsto (jointObservationState D X κ v₀ x) atTop (𝓝 p)}
    ∃ r > (0 : ℝ), ∀ᶠ n in atTop, ∀ᵐ x ∂P,
      dist (jointObservationState D X κ v₀ x n) p < r →
      (1/2 : ℝ) ≤ P[B.indicator (fun _ => (1 : ℝ)) | beforeMenu X n] x := by
  dsimp only
  obtain ⟨r,hr,hN⟩ := h.joint_capture_half hm hp hs
  refine ⟨r,hr,?_⟩
  filter_upwards [hN] with n hn
  let G := {x | dist (jointObservationState D X κ v₀ x n) p < r}
  have hg : MeasurableSet[beforeMenu X n] G :=
    measurableSet_ball.preimage (h.jointState_measurable n)
  have he := conditional_half_of_inter (h.beforeMenu_le n) hg (h.measurableSet_joint_limit p)
    (fun F hF hsub => hn F hF (fun _ hx => hsub hx))
  filter_upwards [he] with x hx
  intro hxin
  rwa [indicator_of_mem (show x ∈ G from hxin)] at hx

/-- Main Proposition 2(i) and the stable-capture clause of A.10. -/
theorem ObjectiveSampling.positive_joint_selection (h : ObjectiveSampling D R X P β κ v₀)
    (hm : RewardMoments D R M₂) {p : Valuation D.ActiveClass} (hp : IsSVE D.reducedTree β p)
    (hs : LocallyAsymptoticallyStable (jointStateDomain D.ActiveClass)
      (IsJointTrajectoryOn D.reducedTree β) (p,propensity D.reducedTree β p)) :
    0 < P {x | Tendsto (jointObservationState D X κ v₀ x) atTop
      (𝓝 (p,propensity D.reducedTree β p))} := by
  obtain ⟨r,hr,hN⟩ :=
    h.joint_capture_half hm ⟨mem_univ _,propensity_mem_positiveSimplex _ _ _⟩ hs
  obtain ⟨N,hafter⟩ := eventually_atTop.1 hN
  obtain ⟨n,hn,E,hE,hpos,hin⟩ := h.late_joint_entry_event hm hp (ball_mem_nhds _ hr) N
  have hc := hafter n hn.le E hE hin
  have he : 0 < P.real E := ENNReal.toReal_pos hpos.ne' (measure_ne_top P E)
  have hpos' := (half_pos he).trans_le hc
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos')
    ((ENNReal.ofReal_toReal_le).trans (measure_mono inter_subset_right))

end CQL.Probability
