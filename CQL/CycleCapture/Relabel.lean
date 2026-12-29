module

public import CQL.CycleCapture.Positive
public import CQL.StochasticCycle.Physical

/-!
# Relabeling the basin and the limit event

A bijection on active classes is an isometry on both state descriptions.
It preserves trajectories and the full physical orbit, in both directions.
-/

@[expose] public section
noncomputable section
namespace CQL.Capture
open Set Filter Metric
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity}
variable {K V : Set (Valuation S × Valuation S)} {p : Valuation S × Valuation S}
variable {I : Type*} [Fintype I] [DecidableEq I] {U : ReducedTree I}
  {e : S ≃ I}
open TableRelabel

omit [DecidableEq S] [DecidableEq I] in
theorem statistic_dist (e : S ≃ I) (x y : Valuation S × Valuation S) :
    dist (jointToSufficient (state e x)) (jointToSufficient (state e y)) =
    dist (jointToSufficient x) (jointToSufficient y) := by
  have hi : Isometry (fun v : Valuation S => v ∘ e.symm) :=
    (IsometryEquiv.piCongrLeft' (Y := fun _ : S => ℝ) e).isometry
  exact (hi.prodMap hi).dist_eq (jointToSufficient x) (jointToSufficient y)

theorem Basin.relabel (h : Basin T β K V) (rel : TableRelabel T U e) :
    Basin U β (state e '' K) (state e '' V) := by
  have hc := state_continuous e
  refine ⟨h.target.image hc,h.compact.image hc,
    image_subset_iff.mpr (fun _ hx => state_domain _ (h.domain hx)),
    image_mono h.inside,?_,?_,?_⟩
  · intro t ht
    rintro _ ⟨z,hz,rfl⟩
    rw [rel.flow z (h.domain (h.inside hz)) t ht]
    exact mem_image_of_mem _ (h.flow t ht hz)
  · obtain ⟨ε,hε,hw⟩ := h.tube
    refine ⟨ε,hε,?_⟩
    rintro x hx _ ⟨z,hz,rfl⟩ hh
    have he : state e (state e.symm x) = x := state_left e.symm x
    refine ⟨_,hw _ (state_domain e.symm hx) _ hz ?_,he⟩
    rwa [← statistic_dist e,he]
  · intro ε hε
    filter_upwards [h.attraction ε hε,eventually_ge_atTop (0:ℝ)] with t ht hpos
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,hq,hd⟩ := ht z hz
    refine ⟨_,mem_image_of_mem _ hq,?_⟩
    rwa [rel.flow z (h.domain hz) t hpos,statistic_dist]

omit [DecidableEq S] [DecidableEq I] in
theorem relabeled_subsequences (e : S ≃ I) (z : ℕ → Valuation S × Valuation S) :
    subsequentialLimits (state e ∘ z) = state e '' subsequentialLimits z := by
  apply Subset.antisymm
  · rintro x ⟨j,hj,hx⟩
    refine ⟨state e.symm x,⟨j,hj,?_⟩,state_left e.symm x⟩
    simpa only [Function.comp_def,state_left] using ((state_continuous e.symm).tendsto x).comp hx
  · rintro _ ⟨x,⟨j,hj,hx⟩,rfl⟩
    exact ⟨j,hj,((state_continuous e).tendsto x).comp hx⟩

end CQL.Capture
