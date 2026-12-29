module

public import CQL.ProjectedCycles.Labels
public import CQL.StochasticCycle.Persistent

/-!
# Periodic stochastic limits for the projected affine path

Compact interior trapping applies to the whole interpolation.
The retained process rules out the singleton before reconstruction.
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
variable {V : Valuation Classes}

theorem eventually_interior {y : ℝ → ℝ × ℝ} {C : Set (ℝ × ℝ)} (hk : IsCompact C)
    (he : ∀ᶠ t in atTop, y t ∈ C) (hi : realTimeLimits y ⊆ Square) :
    ∃ L, IsCompact L ∧ L ⊆ Square ∧ ∀ᶠ t in atTop, y t ∈ L := by
  obtain ⟨U,hU,hsub,hcl⟩ := (isCompact_realTimeLimits hk he).exists_isOpen_closure_subset
    ((isOpen_Ioo.prod isOpen_Ioo).mem_nhdsSet.mpr hi)
  refine ⟨closure U,(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure
    (hcl.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)),hcl,?_⟩
  exact ((tendsto_nhdsSet_realTimeLimits hk he).eventually
    (hU.mem_nhdsSet.mpr hsub)).mono fun _ ht => subset_closure ht

theorem filtered_periodic (h : SourceData θ β V) (hv : PhysicalSelection.{a,i,w} θ β)
    (rel : TableRelabel D.reducedTree θ.tree e)
    (hs : ObjectiveSampling D R X P β κ v₀) (hm : RewardMoments D R M₂) :
    ∀ᵐ x ∂P, let p := θ.readPlane ∘ state e ∘ sufficientInterpolation D X κ v₀ x
      (∃ L, IsCompact L ∧ L ⊆ Square ∧ ∀ᶠ t in atTop, p t ∈ L) ∧
      TracksAllWindows (θ.reducedFlow β) p ∧
      PlanarChains.Internal Square (θ.field β) (realTimeLimits p) (θ.reducedFlow β) ∧
      PlanarOrbit θ β p := by
  filter_upwards [filtered_tracking rel hs hm,hs.jointAffineTracking hm,hs.compact_joint_path hm,
    hs.jointLimitSet hm,hv rel hs hm] with x hx hy hk hc hv'
  obtain ⟨he,_,ha,hb,hi⟩ := hx
  obtain ⟨_,⟨L,hL,_,hstay⟩,_⟩ := hy
  obtain ⟨M,hM,_,_,hz⟩ := hk
  obtain ⟨hn,hc,_,hd,hin,htr⟩ := hc
  have hn' := grid_nonsingleton hM hz hn hv'.variation e (V,propensity θ.tree β V)
  obtain ⟨p,T,hp⟩ := (h.chain_classification (rel.chains ⟨hn,hc,hd,hin,htr⟩)).resolve_left hn'
  refine ⟨?_,ha,hi,⟨p,T,hp.positive,hp.solves,hp.periodic,hp.nonconstant,hp.square,?_⟩⟩
  · refine eventually_interior (hL.image (θ.continuous_project.comp (state_continuous e))) ?_
      hi.subset
    rw [he]
    exact (eventually_ge_atTop (0:ℝ)).mono fun _ ht => mem_image_of_mem _ (hstay ht)
  · rw [hb,hp.image,← range_comp]
    exact congrArg range (funext fun t => θ.project_reconstruct (p t))

end CQL.Cycling.Robust
