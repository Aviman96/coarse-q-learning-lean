module

public import CQL.Saddle.DimensionChange
public import CQL.Ends.Main

/-!
# Simultaneous generic conclusions

Pass to the component theorem on the very set of parameters furnished by
the saddle theorem. The latter already contains the generic graph tests.
Thus the parameter set never depends on the sensitivity, equilibrium or
component inspected. The section at fixed masses uses its own theorem.
-/

@[expose] public section
noncomputable section
namespace CQL.Structure
open Folds Set Filter Regularity Saddle Ends MeasureTheory
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
  {T : ReducedTree S}

structure Generic (T : ReducedTree S) : Prop where
  dynamics : Bifurcations T
  components : GenericEnds T

theorem simultaneous (h : Bifurcations T) : Generic T :=
  ⟨h,generic_ends h.graph⟩

theorem fixed_mass (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, Generic ⟨H,table m π⟩ := by
  obtain ⟨U,hu,hv,hh⟩ := fixed_bifurcations m
  exact ⟨U,hu,hv,fun π hπ => simultaneous (hh π hπ)⟩

theorem joint (H : MenuSupport S) :
    Generically (fun p : Parameters H => Generic ⟨H,p⟩) := by
  obtain ⟨U,hu,hv,hh⟩ := joint_bifurcations H
  exact ⟨U,hu,hv,fun p hp => simultaneous (hh p hp)⟩

theorem item_three (H : MenuSupport S) :
    Generically (fun p : Parameters H => Generic ⟨H,p⟩) ∧
    ∀ m : PositiveSimplex (Menu H),
      ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
        ∀ π ∈ U, Generic ⟨H,table m π⟩ :=
  ⟨joint H,fun m => fixed_mass m⟩

end CQL.Structure
