module

public import CQL.Probability.EntryAverages
import Mathlib.Analysis.Convex.Integral

/-! December 24, Proposition A.10, lines 2473–2515, physical pp. 57–58.
At each fixed finite sensitivity, from every prior the actual harmonic
process can enter any given joint equilibrium neighborhood at an
arbitrarily late deterministic date. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace CQL.Probability
variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
variable [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
variable {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
variable [IsProbabilityMeasure P] {β : Sensitivity} {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- The event witnessing entry is measurable before the menu at the
chosen date, even if the specified neighborhood is not Borel. -/
theorem ObjectiveSampling.late_entryHull_event (h : ObjectiveSampling D R X P β κ v₀)
    {w : Valuation D.ActiveClass × Valuation D.ActiveClass} (hw : w ∈ entryHull D R)
    {U : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)} (hU : U ∈ 𝓝 w) (N : ℕ) :
    ∃ n > N, ∃ E : Set Ω, MeasurableSet[beforeMenu X n] E ∧ 0 < P E ∧
      ∀ x ∈ E, jointToSufficient (jointObservationState D X κ v₀ x n) ∈ U := by
  let := h.armDiscrete
  let := h.classDiscrete
  obtain ⟨n, hn, word, ε, hε, hword⟩ := exists_entry_word X κ v₀ hw hU N
  exact ⟨n, hn, wordEvent X word ε, measurableSet_wordEvent X word ε,
    h.finite_word_pos word hε, hword⟩

/-- An arbitrary integrable frozen outcome vector may live on a different
probability space. Only its possible physical outcomes matter. -/
theorem ObjectiveSampling.late_integral_entry_event (h : ObjectiveSampling D R X P β κ v₀)
    {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ} [IsProbabilityMeasure μ]
    {Y : Ξ → Valuation D.ActiveClass × Valuation D.ActiveClass} (hi : Integrable Y μ)
    (hy : ∀ᵐ z ∂μ, Y z ∈ range (EntryLetter.outcome (D := D) (R := R)))
    {U : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)}
    (hU : U ∈ 𝓝 (∫ z, Y z ∂μ)) (N : ℕ) :
    ∃ n > N, ∃ E : Set Ω, MeasurableSet[beforeMenu X n] E ∧ 0 < P E ∧
      ∀ x ∈ E, jointToSufficient (jointObservationState D X κ v₀ x n) ∈ U := by
  refine h.late_entryHull_event
    ((convex_entryHull D R).integral_mem (isClosed_entryHull D R) ?_ hi) hU N
  filter_upwards [hy] with z hz
  obtain ⟨l, hl⟩ := hz
  exact hl ▸ l.outcome_mem

/-- In particular, arbitrary feasible frozen choice probabilities yield
attainable sufficient-statistic means. The adaptive policy is unchanged. -/
theorem ObjectiveSampling.late_profile_entry_event
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (q : ChoiceProfile D.reducedTree.support)
    {U : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)}
    (hU : U ∈ 𝓝 (selectionMass D.reducedTree q, profileRewardMass D.reducedTree q))
    (N : ℕ) :
    ∃ n > N, ∃ E : Set Ω, MeasurableSet[beforeMenu X n] E ∧ 0 < P E ∧
      ∀ x ∈ E, jointToSufficient (jointObservationState D X κ v₀ x n) ∈ U :=
  h.late_entryHull_event (hm.profile_mem_entryHull q) hU N

theorem ObjectiveSampling.late_profile_entry
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    (q : ChoiceProfile D.reducedTree.support)
    {U : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)}
    (hU : U ∈ 𝓝 (selectionMass D.reducedTree q, profileRewardMass D.reducedTree q))
    (N : ℕ) :
    ∃ n > N, 0 < P {x | jointToSufficient (jointObservationState D X κ v₀ x n) ∈ U} := by
  obtain ⟨n, hn, _, _, hE, hsub⟩ := h.late_profile_entry_event hm q hU N
  exact ⟨n, hn, hE.trans_le (measure_mono hsub)⟩

/-- Every joint equilibrium is attainable in valuation and historical
frequency coordinates. The witnessing event is available at the same
deterministic date for conditioning subsequent estimates. -/
theorem ObjectiveSampling.late_joint_entry_event
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    {p : Valuation D.ActiveClass} (hp : IsSVE D.reducedTree β p)
    {U : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)}
    (hU : U ∈ 𝓝 (p, propensity D.reducedTree β p)) (N : ℕ) :
    ∃ n > N, ∃ E : Set Ω, MeasurableSet[beforeMenu X n] E ∧ 0 < P E ∧
      ∀ x ∈ E, jointObservationState D X κ v₀ x n ∈ U := by
  let := D.reducedSupport.nonempty_class
  let q := logitProfile D.reducedTree.support β p
  let z := (p, propensity D.reducedTree β p)
  have he : (selectionMass D.reducedTree q, profileRewardMass D.reducedTree q) =
      jointToSufficient z := by
    refine Prod.ext rfl (funext fun s => ?_)
    change rewardMass D.reducedTree β p s = propensity D.reducedTree β p s * p s
    rw [← assessment_mul_propensity, mul_comm, ← congrFun hp s]
  have hz : z.2 ∈ positiveFrequencyDomain D.ActiveClass :=
    mem_positiveFrequencyDomain.mpr (propensity_pos D.reducedTree β p)
  have hpre : sufficientToJoint ⁻¹' U ∈ 𝓝
      (selectionMass D.reducedTree q, profileRewardMass D.reducedTree q) := by
    rw [he]
    apply (differentiableAt_sufficientToJoint
      (w := jointToSufficient z) hz).continuousAt.preimage_mem_nhds
    rwa [sufficientToJoint_jointToSufficient hz]
  obtain ⟨n, hn, E, hE, hpos, hhit⟩ := h.late_profile_entry_event hm q hpre N
  refine ⟨n, hn, E, hE, hpos, fun x hx => ?_⟩
  have hp' : (jointObservationState D X κ v₀ x n).2 ∈ positiveFrequencyDomain D.ActiveClass :=
    mem_positiveFrequencyDomain.mpr fun s =>
      div_pos (prior_add_visitsBefore_pos κ _ _ _) (priorMass_add_time_pos _ _)
  have hmem := hhit x hx
  rwa [mem_preimage, sufficientToJoint_jointToSufficient hp'] at hmem

/-- Proposition A.10, first assertion. The deterministic date is chosen
after the equilibrium, neighborhood and arbitrary lower date are fixed. -/
theorem ObjectiveSampling.late_joint_entry
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    {p : Valuation D.ActiveClass} (hp : IsSVE D.reducedTree β p)
    {U : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)}
    (hU : U ∈ 𝓝 (p, propensity D.reducedTree β p)) (N : ℕ) :
    ∃ n > N, 0 < P {x | jointObservationState D X κ v₀ x n ∈ U} := by
  obtain ⟨n, hn, _, _, hE, hsub⟩ := h.late_joint_entry_event hm hp hU N
  exact ⟨n, hn, hE.trans_le (measure_mono hsub)⟩

/-- The assertion also holds for neighborhoods relative to the actual
joint domain, whose frequency coordinate has total mass one. -/
theorem ObjectiveSampling.late_joint_entry_within
    (h : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂)
    {p : Valuation D.ActiveClass} (hp : IsSVE D.reducedTree β p)
    {U : Set (Valuation D.ActiveClass × Valuation D.ActiveClass)}
    (hU : U ∈ 𝓝[jointStateDomain D.ActiveClass] (p, propensity D.reducedTree β p)) (N : ℕ) :
    ∃ n > N, 0 < P {x | jointObservationState D X κ v₀ x n ∈ U} := by
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨n, hn, hpos⟩ := h.late_joint_entry hm hp hV N
  refine ⟨n, hn, hpos.trans_le (measure_mono_ae ?_)⟩
  filter_upwards [h.activeChoices] with x hx hVx
  exact hsub ⟨hVx, mem_univ _, retainedFrequency_mem_simplex hx n⟩

end CQL.Probability
