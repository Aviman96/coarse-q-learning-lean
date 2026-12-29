module

public import CQL.Saddle.NearbyRoots

/-!
# Saddle-node bifurcations for both mean fields

December 24, Appendix B.1, lines 2777–2791 and 3123–3153.
The same generic set gives the fold charts, both dynamical
nondegeneracy tests and the neighboring unstable dimensions
simultaneously for all singular equilibria.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity
variable {β : Sensitivity} {v : Valuation S}

structure Bifurcations (T : ReducedTree S) : Prop extends Dynamics T where
  neighbors : ∀ {β v}, IsSVE T β v → ¬ RegularAt T β v → Neighbors T β v

theorem SpectralGraph.bifurcations (h : SpectralGraph T) : Bifurcations T :=
  ⟨h.dynamics,fun hv hn => neighboring (h.dynamics.nodes hv hn).2.1 (h.normalized hv hn)⟩

theorem fixed_bifurcations (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, Bifurcations ⟨H,table m π⟩ := by
  obtain ⟨U,hu,hv,hh⟩ := fixed_spectrum m
  exact ⟨U,hu,hv,fun π hπ => (hh π hπ).bifurcations⟩

theorem joint_bifurcations (H : MenuSupport S) :
    Generically (fun p : Parameters H => Bifurcations ⟨H,p⟩) := by
  obtain ⟨U,hu,hv,hh⟩ := joint_spectrum H
  exact ⟨U,hu,hv,fun p hp => (hh p hp).bifurcations⟩

end CQL.Saddle
