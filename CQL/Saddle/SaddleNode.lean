module

public import CQL.Saddle.Joint

/-!
# Generic saddle-node conditions at all singular equilibria

Each parameter regime gives a single residual, full-measure family.
At each singular point the height projection is Morse and exactly
one side of the critical level has two nearby equilibria. The two
smooth extensions agree with the physical fields at every admissible
parameter. Each has a simple zero eigenvalue, all remaining
characteristic roots off the imaginary axis, and both differential
nondegeneracy tests.
-/

@[expose] public section
noncomputable section
namespace CQL.Saddle
open CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S} {T : ReducedTree S}
open Regularity

structure Dynamics (T : ReducedTree S) : Prop where
  graph : GenericGraph T
  nodes : ∀ {β v}, IsSVE T β v → ¬ RegularAt T β v →
    0 < (β:ℝ) ∧ PairAt T β v ∧
    SaddleNode (normalized T) (v,(β:ℝ)) ∧ SaddleNode (physical T β v) (center β S)

theorem SpectralGraph.dynamics (h : SpectralGraph T) : Dynamics T := by
  refine ⟨h.graph,?_⟩
  intro b w hw hn
  exact ⟨singular_pos hw hn,(h.graph.1.fold _ _ hw hn).2,h.normalized_node hw hn,
    h.physical_node hw hn⟩

theorem fixed_nodes (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, Dynamics ⟨H,table m π⟩ := by
  obtain ⟨U,hu,hv,hh⟩ := fixed_spectrum m
  exact ⟨U,hu,hv,fun π hπ => (hh π hπ).dynamics⟩

theorem joint_nodes (H : MenuSupport S) :
    Generically (fun p : Parameters H => Dynamics ⟨H,p⟩) := by
  obtain ⟨U,hu,hv,hh⟩ := joint_spectrum H
  exact ⟨U,hu,hv,fun p hp => (hh p hp).dynamics⟩

end CQL.Saddle
