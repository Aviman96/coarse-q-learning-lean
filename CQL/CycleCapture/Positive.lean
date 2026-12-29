module

public import CQL.CycleCapture.Selection

/-!
# Positive capture from an attainable phase

Attainability only asks for a feasible mean in sufficient statistics.
The event of entry is measurable in the history before the next menu.
-/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter MeasureTheory Probability Metric
open scoped Topology
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  {p : Valuation D.ActiveClass × Valuation D.ActiveClass}
  {γ : ℝ → Valuation D.ActiveClass × Valuation D.ActiveClass}
  {V : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)} {τ : ℝ}

theorem conditional_bound (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hb : Basin D.reducedTree β (range γ) V)
    (hγ : IsJointTrajectoryOn D.reducedTree β γ univ)
    (ht : 0 < τ) (hper : Function.Periodic γ τ) (hp : p ∈ range γ) :
    let B := {x | subsequentialLimits (jointObservationState D X κ v₀ x) = range γ}
    MeasurableSet B ∧ ∃ r > (0:ℝ), ∀ᶠ n in atTop, ∀ᵐ x ∂P,
      dist (jointObservationState D X κ v₀ x n) p < r →
      (1/2 : ℝ) ≤ P[B.indicator (fun _ => (1 : ℝ)) | beforeMenu X n] x := by
  intro B
  have hmB : MeasurableSet B := measurable_exact hb.target.isClosed
    (fun n => (h.jointState_measurable n).mono (h.beforeMenu_le n) le_rfl)
  obtain ⟨r,hr,hN⟩ := capture_half h hm hb hγ ht hper hp
  refine ⟨hmB,r,hr,?_⟩
  filter_upwards [hN] with n hn
  let G := {x | dist (jointObservationState D X κ v₀ x n) p < r}
  have hg : MeasurableSet[beforeMenu X n] G :=
    measurableSet_ball.preimage (h.jointState_measurable n)
  have he := conditional_half_of_inter (h.beforeMenu_le n) hg hmB
    (fun F hF hsub => hn F hF (fun _ hx => hsub hx))
  filter_upwards [he] with x hx
  intro hxin
  rwa [indicator_of_mem (show x ∈ G from hxin)] at hx

theorem late_phase (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hp : p ∈ jointStateDomain D.ActiveClass)
    (q : ChoiceProfile D.reducedTree.support)
    (he : (selectionMass D.reducedTree q, profileRewardMass D.reducedTree q) = jointToSufficient p)
    {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ n > N, ∃ E : Set Ω, MeasurableSet[beforeMenu X n] E ∧ 0 < P E ∧
      ∀ x ∈ E, dist (jointObservationState D X κ v₀ x n) p < r := by
  let := D.reducedSupport.nonempty_class
  have hz : p.2 ∈ positiveFrequencyDomain D.ActiveClass := mem_positiveFrequencyDomain.mpr hp.2.1
  have hpre : sufficientToJoint ⁻¹' ball p r ∈ 𝓝
      (selectionMass D.reducedTree q, profileRewardMass D.reducedTree q) := by
    rw [he]
    apply (differentiableAt_sufficientToJoint
      (w := jointToSufficient p) hz).continuousAt.preimage_mem_nhds
    rw [sufficientToJoint_jointToSufficient hz]
    exact ball_mem_nhds p hr
  obtain ⟨n,hn,E,hE,hpos,hhit⟩ := h.late_profile_entry_event hm q hpre N
  refine ⟨n,hn,E,hE,hpos,?_⟩
  intro x hx
  have hx' : (jointObservationState D X κ v₀ x n).2 ∈ positiveFrequencyDomain D.ActiveClass :=
    mem_positiveFrequencyDomain.mpr fun s =>
      div_pos (prior_add_visitsBefore_pos κ _ _ _) (priorMass_add_time_pos _ _)
  have hmem := hhit x hx
  rwa [mem_preimage,sufficientToJoint_jointToSufficient hx',mem_ball] at hmem

theorem positive (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (hb : Basin D.reducedTree β (range γ) V)
    (hγ : IsJointTrajectoryOn D.reducedTree β γ univ)
    (ht : 0 < τ) (hper : Function.Periodic γ τ) (hp : p ∈ range γ)
    (q : ChoiceProfile D.reducedTree.support)
    (he : (selectionMass D.reducedTree q, profileRewardMass D.reducedTree q) = jointToSufficient p) :
    0 < P {x | subsequentialLimits (jointObservationState D X κ v₀ x) = range γ} := by
  obtain ⟨r,hr,hN⟩ := capture_half h hm hb hγ ht hper hp
  obtain ⟨N,hafter⟩ := eventually_atTop.1 hN
  obtain ⟨n,hn,E,hE,hpos,hin⟩ := late_phase h hm (hb.domain (hb.inside hp)) q he hr N
  have hc := hafter n hn.le E hE hin
  have hpos' := (half_pos (ENNReal.toReal_pos hpos.ne' (measure_ne_top P E))).trans_le hc
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos')
    (ENNReal.ofReal_toReal_le.trans (measure_mono inter_subset_right))

end CQL.Capture
