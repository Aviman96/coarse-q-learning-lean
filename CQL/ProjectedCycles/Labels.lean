module

public import CQL.ProjectedCycles.Dynamics
public import CQL.ProjectedCycles.Interpolation

/-!
# Frequency projection in the original labels

One full-measure event suffices for all real starts and bounded windows.
Both interpolations use the physical clock with the retained prior.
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

theorem filtered_tracking (rel : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let z := jointObservationState D X κ v₀ x
      let p := θ.readPlane ∘ state e ∘ sufficientInterpolation D X κ v₀ x
      p = θ.project ∘ state e ∘ jointInterpolation D X κ v₀ x ∧
      p = (retainedMesh D κ).affine (θ.project ∘ state e ∘ z) ∧
      TracksAllWindows (θ.reducedFlow β) p ∧
      realTimeLimits p = θ.project '' (state e '' subsequentialLimits z) ∧
      PlanarChains.Internal Square (θ.field β) (realTimeLimits p) (θ.reducedFlow β) := by
  filter_upwards [hs.jointAffineTracking hm,hs.jointLimitSet hm] with x hx hc
  let y := jointInterpolation D X κ v₀ x
  obtain ⟨_,⟨L,hk,hd,hy⟩,had,ht,hl⟩ := hx
  obtain ⟨hn,hc,_,hb,hi,htr⟩ := hc
  have he : ∀ᶠ t in atTop, y t ∈ L := (eventually_ge_atTop (0:ℝ)).mono fun _ ht => hy ht
  have he' : ∀ᶠ t in atTop, (state e ∘ y) t ∈ state e '' L :=
    he.mono fun _ hz => mem_image_of_mem _ hz
  have hr : realTimeLimits (state e ∘ y) =
      state e '' subsequentialLimits (jointObservationState D X κ v₀ x) :=
    (continuous_realTimeLimits hk he (state_continuous e)
      (.of_forall fun _ => rfl)).trans (congrArg (state e '' ·) hl)
  have hc' : IsJointChainSet θ.tree β (realTimeLimits (state e ∘ y)) := by
    rw [hr]
    exact rel.chains ⟨hn,hc,hb,hi,htr⟩
  have hd' : state e '' L ⊆ jointStateDomain Classes :=
    image_subset_iff.mpr (fun _ hz => state_domain _ (hd hz))
  obtain ⟨ha,hb',hc''⟩ := projected_tracking (hk.image (state_continuous e)) hd' he' hc'
    (transport_tracking rel had ht)
  exact ⟨rfl,projection_mesh _ _ _ _,ha,hb'.trans (congrArg (θ.project '' ·) hr),hc''⟩

end CQL.Cycling.Robust
