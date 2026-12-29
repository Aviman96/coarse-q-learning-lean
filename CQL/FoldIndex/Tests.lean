module

public import CQL.FoldIndex.Payoff
public import CQL.FoldIndex.TiltPath
public import CQL.FoldIndex.Finiteness
public import CQL.FoldIndex.Total
public import CQL.Critical.GenericCritical

/-!
# Generic equivalences at every finite sensitivity

For each individual equilibrium, the four families use the same local
degree. All statements are simultaneous over the entire graph and use
one common generic set in each regime. Only distinctness of critical
levels depends on connectivity.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

open Critical MeasureTheory

structure Tests (T : ReducedTree S) : Prop where
  graph : GenericGraph T
  finite : (singularSet T).Finite
  zero : ∀ β v, IsSVE T β v → ¬ RegularAt T β v → Degree.equilibriumIndex T β v = 0
  criteria : ∀ β v, IsSVE T β v →
    (Degree.equilibriumIndex T β v ≠ 0 ↔ RegularAt T β v) ∧
    (SensitivityEssential T β v ↔ RegularAt T β v) ∧
    (PayoffEssential T β v ↔ RegularAt T β v) ∧
    (MassEssential T β v ↔ RegularAt T β v) ∧
    (JointEssential T β v ↔ RegularAt T β v)

theorem tests (h : GenericGraph T) : Tests T :=
  ⟨h,singular_finite T,fun _ _ => fold_index h.1,fun _ _ hv =>
    ⟨index_iff h.1 hv,sensitivity_iff h.1 hv,payoff_iff h.1 hv,
      mass_iff h.1 hv,joint_iff h.1 hv⟩⟩

theorem fixed_tests (m : PositiveSimplex (Menu H)) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ π ∈ U, Tests ⟨H,table m π⟩ := by
  obtain ⟨U,hu,hv,ht⟩ := fixed_graph m
  exact ⟨U,hu,hv,fun π hπ => tests (ht π hπ)⟩

theorem joint_tests (H : MenuSupport S) :
    Generically (fun p : Parameters H => Tests ⟨H,p⟩) := by
  obtain ⟨U,hu,hv,ht⟩ := joint_graph H
  exact ⟨U,hu,hv,fun p hp => tests (ht p hp)⟩

end CQL.FoldIndex
