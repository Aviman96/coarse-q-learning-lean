module

public import CQL.NestedDisks.Cycle
public import CQL.NestedDisks.CompactFlow
public import CQL.NestedDisks.Frontiers
public import CQL.NestedDisks.Chains
public import CQL.PlanarChains.Conclusion

/-!
# Limit boundary of nested cycles

December 24, E.6, lines 5796–5819. The source and even the absence of
equilibria are unnecessary at this stage. All estimates are for the
actual cycle images. The first closed filling supplies the common
compact container on which the original flow is continuous.
-/

@[expose] public section
noncomputable section
namespace CQL.NestedDisks
open Set Filter AnalyticFlow PeriodRegion
open scoped Topology

variable {D : Set Plane} {F : Plane → Plane} (A : ℕ → Cycle D F)

/-- Boundary of the intersection of the closed filled regions. -/
def rim := frontier (⋂ n, (A n).disk)

structure BoundaryLimit : Prop where
  compact : IsCompact (rim A)
  connected : IsConnected (rim A)
  empty_interior : interior (rim A) = ∅
  contained : rim A ⊆ D
  estimates : ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
    (∀ x ∈ (A n).orbit, ∃ y ∈ rim A, dist x y < ε) ∧
    (∀ y ∈ rim A, ∃ x ∈ (A n).orbit, dist y x < ε)
  hausdorff : Tendsto (fun n => Metric.hausdorffDist (A n).orbit (rim A)) atTop (𝓝 0)
  invariant : ∀ t, evolve D F t '' rim A = rim A
  internal : PlanarChains.Internal D F (rim A) (evolve D F)

/-- On a closed filling inside the domain the flow continues for every
signed time. The chain segments transferred from nearby cycles remain
in the limiting boundary throughout. -/
theorem boundary_limit (hD : IsOpen D) (hF : AnalyticOnNhd ℝ F D)
    (hs : (A 0).disk ⊆ D) (hd : Antitone fun n => (A n).disk) : BoundaryLimit A := by
  let L := ⋂ n, (A n).disk
  have hc (n : ℕ) := (A n).compact
  have hb (n : ℕ) := (A n).boundary hD hF
  have hf (n : ℕ) : IsConnected (frontier (A n).disk) := by
    rw [hb]
    exact (A n).orbit_connected
  obtain ⟨hk,he,hn⟩ := limit_frontier hd hc hf
  have hclosed : IsClosed L := isClosed_iInter (fun n => (hc n).isClosed)
  have sub : rim A ⊆ (A 0).disk := hclosed.frontier_subset.trans (iInter_subset _ 0)
  have hsat : Saturated D F L := by
    intro x t y hr hx
    exact mem_iInter.mpr fun i => (A i).saturated hF hr (mem_iInter.mp hx i)
  have ha : Saturated D F (rim A) := by
    intro x t y hr hx
    exact ⟨hsat.closure hD hF hr hx.1,fun hy => hx.2 (hsat.interior hD hF (backwards hr) hy)⟩
  have est (ε : ℝ) (hp : 0 < ε) : ∀ᶠ n in atTop,
      (∀ x ∈ (A n).orbit, ∃ y ∈ rim A, dist x y < ε) ∧
      (∀ y ∈ rim A, ∃ x ∈ (A n).orbit, dist y x < ε) := by
    filter_upwards [frontier_estimates hd hc hp] with i hi
    rwa [hb] at hi
  refine ⟨hk,hn,he,sub.trans hs,est,?_,equality_invariance hD hF hk (sub.trans hs) ha,?_⟩
  · simpa only [hb,rim] using frontier_convergence hd hc
  have sub' (n : ℕ) : (A n).orbit ⊆ (A 0).disk :=
    (A n).in_disk.trans (hd (Nat.zero_le n))
  have chains : InternallyChainTransitive (evolve D F) (rim A) := by
    refine (periodic_limit (L := rim A) (K := fun n => (A n).orbit) (hc 0) hk sub sub' ?_
      (continuous_flow hD hF (hc 0) hs ((A 0).saturated hF)) ?_).2
    · intro n
      refine ⟨(A n).γ,(A n).p,(A n).pos,(A n).periodic,?_,rfl⟩
      intro t _ s
      rw [add_comm]
      exact ((A n).entire.run s t).flow_eq hF
    intro ε hp
    filter_upwards [est ε hp] with i hi
    refine ⟨hi.1,?_⟩
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hi.2 y hy
    exact ⟨x,hx,(dist_comm _ _).trans_lt hxy⟩
  exact ⟨hk,hn.nonempty,sub.trans hs,
    ⟨fun _ hx => flow_zero hF (hs (sub hx)),
      fun _ hx => ha.forward_solution hD hF hk (sub.trans hs) hx⟩,chains⟩

/-- A fixed interior buffer excludes the entire closed neighborhood,
including its own boundary. -/
theorem rim_avoids {U V : Set Plane} (hu : U ⊆ interior V)
    (hv : ∀ n, V ⊆ (A n).disk) : Disjoint U (rim A) :=
  disjoint_left.mpr fun _ hx hy => hy.2 (interior_mono (subset_iInter hv) (hu hx))

end CQL.NestedDisks
