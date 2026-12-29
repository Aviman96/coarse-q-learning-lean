module

public import CQL.ProjectedCycles.Drift
public import CQL.ProjectedCycles.Limit

/-!
# Drift error on the actual affine path

All estimates use the same pathwise compact set. No rate of stochastic
convergence or pathwise bound on a reward draw is required.
-/

@[expose] public section
noncomputable section
namespace CQL.Cycling.Robust
open Set Filter Metric
open scoped Topology
variable {θ : Θ} {β : Sensitivity} {K : Set Joint} {Z : ℝ → Joint}
  {q : ℝ × ℝ} {w : Joint} {b : ℝ}
open TableRelabel MeasureTheory Probability
universe a i w
variable {A : Type a} {S : Type i} {Ω : Type w} [Fintype A] [DecidableEq A]
  [Fintype S] [DecidableEq S] [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {R : RewardLaws A} {X : Draws Ω A S} {P : Measure Ω}
  [IsProbabilityMeasure P] {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}
  {e : D.ActiveClass ≃ Classes}

theorem filtered_errors (rel : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let W := state e ∘ sufficientInterpolation D X κ v₀ x
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ (0:ℝ),
        ‖θ.forcing β (W t)‖ ≤ C * ‖θ.errors (W t)‖) ∧
      Tendsto (θ.errors ∘ W) atTop (𝓝 0) ∧ Tendsto (θ.forcing β ∘ W) atTop (𝓝 0) := by
  filter_upwards [hs.jointLimitSet hm, hs.sufficientAffineTracking hm,
    hs.sufficientInterpolation_limits hm] with x hc ha hl
  obtain ⟨_,hk,_,hd,hi,_⟩ := hc
  obtain ⟨⟨G,hG,hD,hW⟩,_⟩ := ha
  let W := sufficientInterpolation D X κ v₀ x
  let y := sufficientToJoint ∘ W
  let L := subsequentialLimits (jointObservationState D X κ v₀ x)
  have ho : HasCompactJointOrbits θ.tree β (state e '' L) :=
    rel.compact_orbits (HasCompactJointOrbits.of_invariant hk hd hi)
  have hD' : state e '' G ⊆ sufficientStateDomain Classes := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨fun i => (hD hz).1.1 (e.symm i),(e.symm.sum_comp z.1).trans (hD hz).1.2⟩,trivial⟩
  obtain ⟨C,hC,h⟩ := θ.share_error β (hG.image (state_continuous e)) hD'
  have hb (t : ℝ) (ht : 0 ≤ t) :
      ‖θ.forcing β (state e (W t))‖ ≤ C * ‖θ.errors (state e (W t))‖ :=
    h _ (mem_image_of_mem _ (hW ht))
  have hy : Tendsto y atTop (𝓝ˢ L) := by
    unfold L
    rw [← hl]
    refine tendsto_nhdsSet_realTimeLimits (hG.image_of_continuousOn
      (f := sufficientToJoint) ?_) ?_
    · exact fun z hz => (differentiableAt_sufficientToJoint
        (w := z) (mem_positiveFrequencyDomain.mpr (hD hz).1.1)).continuousAt.continuousWithinAt
    · exact (eventually_ge_atTop (0:ℝ)).mono fun _ ht => mem_image_of_mem _ (hW ht)
  have he : Tendsto (θ.errors ∘ state e ∘ W) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_def.mpr ?_
    intro A hA
    obtain ⟨O,hOA,hO,h0⟩ := _root_.mem_nhds_iff.mp hA
    have hg : L ⊆ (θ.discrepancy i ∘ state e) ⁻¹' O := by
      intro z hz
      have hz' : θ.discrepancy i (state e z) = 0 :=
        sub_eq_zero.mpr (θ.weighted_project ho (mem_image_of_mem _ hz) i)
      change θ.discrepancy i (state e z) ∈ O
      rw [hz']
      exact h0
    have hpre := (hO.preimage ((θ.continuous_discrepancy i).comp
      (state_continuous e))).mem_nhdsSet.mpr hg
    filter_upwards [hy.eventually hpre,eventually_ge_atTop (0:ℝ)] with t ht ht'
    change θ.errors (state e (W t)) i ∈ A
    rw [θ.errors_joint (hD' (mem_image_of_mem _ (hW ht')))]
    exact hOA ht
  refine ⟨⟨C,hC,hb⟩,he,?_⟩
  apply squeeze_zero_norm' ?_ (show Tendsto
    (fun t => C * ‖θ.errors (state e (W t))‖) atTop (𝓝 0) by
      simpa using he.norm.const_mul C)
  exact (eventually_ge_atTop (0:ℝ)).mono fun t ht => hb t ht

end CQL.Cycling.Robust
