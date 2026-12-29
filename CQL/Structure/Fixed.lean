module

public import CQL.FoldIndex.Main
public import CQL.Ends.Main
public import CQL.Direct.ConnectedComponents
public import CQL.Direct.HighBranches
public import CQL.Degree.Application
public import CQL.Equilibrium.Existence

/-!
# Equilibrium structure for every fixed tree

Parts (i) and (ii) of December 24 B.1. The exceptional set is the actual
set of nonhyperbolic levels. The interval decompositions, the tail and
hyperbolicity outside this set therefore use the same set. A singular
fiber may have several roots in the same component.
-/

@[expose] public section
noncomputable section
namespace CQL.Structure
open Folds Set Filter Regularity Regularity.Continuation
open ExpTangent Tail Direct Degree FoldIndex
open scoped Topology Classical
variable {S : Type*} [Fintype S] [DecidableEq S]

structure Fixed (T : ReducedTree S) : Prop extends AllTrees T where
  zero : ∃! v, IsSVE T 0 v
  relative : ∀ β, sveSet T β ⊆ intrinsicInterior ℝ (payoffBox T)
  levels : (exceptional T).Finite ∧ exceptional T ⊆ Ioi 0
  regularity : ∀ {β : Sensitivity}, (β : ℝ) ∉ exceptional T → ∀ {v}, IsSVE T β v →
    HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)) ∧
    HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian T β v))
  paths : ∀ z ∈ equilibriumGraph T, pathComponentIn (equilibriumGraph T) z =
    connectedComponentIn (equilibriumGraph T) z
  degree : ∀ {U}, U ∈ connectedComponentIn (equilibriumGraph T) '' equilibriumGraph T →
    ∀ β, indexSum T (slices U) β = if U = principal T then 1 else 0
  essential : ∀ β, ∃ v, IsSVE T β v ∧ v ∈ slices (principal T) β ∧
    equilibriumIndex T β v ≠ 0 ∧ JointEssential T β v
  intervals : ∀ I : Set ℝ, IsOpen I → I.Nonempty → IsPreconnected I →
    I ⊆ Ioi 0 \ exceptional T →
    ∃ n : ℕ, 0 < n ∧ ∃ b : Fin n → ℝ → Valuation S, Sections T I b
  uniform : Tendsto (fun β : Sensitivity =>
    sSup ((fun v : Valuation S => Metric.infDist v (lsveSet T)) '' sveSet T β)) atTop (𝓝 0)

theorem fixed (T : ReducedTree S) : Fixed T where
  toAllTrees := fixed_tree T
  zero := existsUnique_isSVE_zero T
  relative := sveSet_subset_intrinsicInterior T
  levels := ⟨(analytic_intervals T).1,(analytic_intervals T).2.1⟩
  regularity := fun {_} hb {_} hv => hyperbolic_outside T hb hv
  paths := (connected_components T).2
  degree := fun {_} hU => component_degree T hU
  essential := principal_essential T
  intervals := (analytic_intervals T).2.2
  uniform := (lsveSet_nonempty_isCompact_and_tendsto T).2.2

end CQL.Structure
