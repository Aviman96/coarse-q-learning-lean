module

public import CQL.Examples.RobustObservation
public import CQL.Probability.JointLimitSet

/-!
# The general plane and observables on the actual physical path

December 24, pp. 26–27 and E.2, lines 5368–5427 and 5499.
The compact limit set from A.5 gives an independent proof of almost
sure disappearance of the three affine discrepancies. A nonsingleton
limit set is enough for the asserted failure of convergence.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace CQL.Cycling.Robust
open Probability

variable {θ : Θ} {β : Sensitivity}

/-- Along a relatively compact discrete path, any invariant compact
cluster set of the joint equation gives the affine and filter conclusions. -/
theorem observed_plane {S : Type*} [Fintype S] [DecidableEq S]
    {U : ReducedTree S} {e : S ≃ Classes} (h : TableRelabel U θ.tree e)
    {y : ℕ → Valuation S × Valuation S} {K : Set (Valuation S × Valuation S)}
    (hc : IsCompact K) (hm : ∀ n, y n ∈ K) (hl : HasCompactJointOrbits U β (subsequentialLimits y)) :
    let z := TableRelabel.state e ∘ y
    (∀ i, Tendsto (θ.discrepancy i ∘ z) atTop (𝓝 0)) ∧
    ∃ L : Set (ℝ × ℝ), IsCompact L ∧ L ⊆ Square ∧ ∀ᶠ n in atTop, θ.project (z n) ∈ L := by
  let z := TableRelabel.state e ∘ y
  let M := TableRelabel.state e '' subsequentialLimits y
  have ho : HasCompactJointOrbits θ.tree β M := h.compact_orbits hl
  have ht : Tendsto y atTop (𝓝ˢ (subsequentialLimits y)) :=
    hc.tendsto_nhdsSet_of_mapClusterPt (.of_forall hm)
      (fun _ _ hp => mem_subsequentialLimits_iff_mapClusterPt.mpr hp)
  have he : Tendsto z atTop (𝓝ˢ M) := by
    refine tendsto_def.mpr ?_
    intro A hA
    obtain ⟨O,hO,hMO,hOA⟩ := mem_nhdsSet_iff_exists.mp hA
    have H := (hO.preimage (TableRelabel.state_continuous e)).mem_nhdsSet.mpr
      (image_subset_iff.mp hMO)
    exact (ht.eventually H).mono fun _ hn => hOA hn
  constructor
  · intro i
    refine tendsto_def.mpr ?_
    intro A hA
    obtain ⟨O,hOA,hO,h0⟩ := mem_nhds_iff.mp hA
    have hsub : M ⊆ θ.discrepancy i ⁻¹' O := by
      intro p hp
      have hz : θ.discrepancy i p = 0 := sub_eq_zero.mpr (θ.weighted_project ho hp i)
      exact mem_preimage.mpr (hz.symm ▸ h0)
    exact (he.eventually ((hO.preimage (θ.continuous_discrepancy i)).mem_nhdsSet.mpr
      hsub)).mono fun _ hn => hOA hn
  · have hd : θ.project '' M ⊆ Square := by
      rintro _ ⟨p,hp,rfl⟩
      exact θ.project_mem ho hp
    obtain ⟨O,hO,hsub,hcl⟩ := (ho.compact.image θ.continuous_project).exists_isOpen_closure_subset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhdsSet.mpr hd)
    exact ⟨closure O,(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
      (hcl.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)), hcl,
      (he.eventually ((hO.preimage θ.continuous_project).mem_nhdsSet.mpr
        (image_subset_iff.mp hsub))).mono fun _ ht => subset_closure ht⟩

variable {A S Ω : Type*} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace Ω]
  {D : ObjectiveModel A S} {e : D.ActiveClass ≃ Classes} {R : RewardLaws A}
  {X : Draws Ω A S} {P : Measure Ω} [IsProbabilityMeasure P]
  {κ : Prior S} {v₀ : Valuation S} {M₂ : ℝ}

/-- No restriction on the five means beyond the model assumptions is
needed for the path to approach the plane and enter an interior compact set. -/
theorem physical_plane (h : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let z := TableRelabel.state e ∘ jointObservationState D X κ v₀ x
      (∀ i, Tendsto (θ.discrepancy i ∘ z) atTop (𝓝 0)) ∧
      ∃ L : Set (ℝ × ℝ), IsCompact L ∧ L ⊆ Square ∧ ∀ᶠ n in atTop, θ.project (z n) ∈ L := by
  filter_upwards [hs.jointLimitSet hm, hs.compact_joint_path hm] with x hlim htrap
  obtain ⟨_,hc,_,hd,hi,_⟩ := hlim
  obtain ⟨K,hK,_,_,hmem⟩ := htrap
  exact observed_plane h hK hmem (HasCompactJointOrbits.of_invariant hc hd hi)

/-- An exact reduction of both observable nonconvergence assertions to
failure of convergence of the joint observation sequence. -/
theorem variation_of_no_joint_limit (h : TableRelabel D.reducedTree θ.tree e)
    (hv : θ.w < θ.v) (hz : θ.t < θ.z) (hb : 0 < β)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let y := jointObservationState D X κ v₀ x
      (¬ ∃ p, Tendsto y atTop (𝓝 p)) → ObservableVariation D.reducedTree β y := by
  filter_upwards [hs.jointLimitSet hm, hs.compact_joint_path hm] with x hlim htrap
  obtain ⟨⟨p,hp⟩,hc,_,hd,hi,_⟩ := hlim
  obtain ⟨K,hK,_,_,hmem⟩ := htrap
  intro y hn
  apply observable_variation h hv hz hb (HasCompactJointOrbits.of_invariant hc hd hi)
  by_contra ht
  apply hn
  refine ⟨p,hK.tendsto_nhds_of_unique_mapClusterPt (.of_forall hmem) ?_⟩
  intro q _ hq
  by_contra hne
  exact ht ⟨q,mem_subsequentialLimits_iff_mapClusterPt.mpr hq,p,hp,hne⟩

theorem variation_of_periodic (h : TableRelabel D.reducedTree θ.tree e)
    (hv : θ.w < θ.v) (hz : θ.t < θ.z) (hb : 0 < β)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P,
      let y := jointObservationState D X κ v₀ x
      IsNonconstantJointOrbit D.reducedTree β (subsequentialLimits y) →
        ObservableVariation D.reducedTree β y := by
  filter_upwards [hs.jointLimitSet hm] with x hlim
  obtain ⟨_,hc,_,hd,hi,_⟩ := hlim
  intro y hper
  apply observable_variation h hv hz hb (HasCompactJointOrbits.of_invariant hc hd hi)
  obtain ⟨γ,_,_,_,_,⟨t,s,hne⟩,he⟩ := hper
  rw [← he]
  exact ⟨_,mem_range_self t,_,mem_range_self s,hne⟩

end CQL.Cycling.Robust
