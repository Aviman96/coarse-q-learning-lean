module

public import CQL.FoldIndex.Tests
public import CQL.Direct.GraphDimension
public import CQL.Direct.Components
public import CQL.Equilibrium.ContinuationFiber
public import CQL.Equilibrium.EquilibriumIndex

/-!
# Main Theorem 1

Items (i) and (ii) concern an arbitrary fixed tree. Genericity in
item (iii) changes the incidence table at a fixed positive mass
vector. It does not impose any genericity restriction on the tree in
the first two items. The chart and fold conclusions do not require
connectivity of the co-occurrence graph.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

open ExpTangent Tail Direct Critical MeasureTheory

structure AllTrees (T : ReducedTree S) : Prop where
  fibers : ∀ β, (sveSet T β).Nonempty ∧ (sveSet T β).Finite
  upper : UpperHemicontinuous (sveSet T)
  dimension : dimH (equilibriumGraph T) = 1
  coordinates : (interior (Prod.fst '' equilibriumGraph T)).Nonempty ∧
    ∀ n : ℕ, ∀ f : (ℝ × Valuation S) →L[ℝ] (Fin n → ℝ),
      (interior (f '' equilibriumGraph T)).Nonempty → n ≤ 1
  components : (connectedComponentIn (equilibriumGraph T) '' equilibriumGraph T).Finite ∧
    (pathComponentIn (equilibriumGraph T) '' equilibriumGraph T).Finite
  exceptional_levels : ∃ B : Set ℝ, B.Finite ∧ B ⊆ Ioi 0 ∧
    ∀ β : Sensitivity, (β : ℝ) ∉ B → ∀ v, IsSVE T β v →
      HyperbolicSpectrum (complexCharacteristicRoots (normalizedJacobian T β v)) ∧
      HyperbolicSpectrum (complexCharacteristicRoots (jointTangentJacobian T β v))
  continuation : ∀ β v, IsSVE T β v → RegularAt T β v →
    ∃ b : ℝ → Valuation S, b (β : ℝ) = v ∧ AnalyticAt ℝ b (β : ℝ) ∧
      ∃ U : Set (Valuation S), IsOpen U ∧ v ∈ U ∧
        ∀ᶠ t : Sensitivity in 𝓝 β, AnalyticAt ℝ b (t : ℝ) ∧
          U ∩ sveSet T t = {b (t : ℝ)} ∧ RegularAt T t (b (t : ℝ))
  count : ∀ β, Regular T β → Odd (sveSet T β).ncard ∧
    ∀ᶠ t in 𝓝 β, Regular T t ∧ (sveSet T t).Finite ∧ (sveSet T t).ncard = (sveSet T β).ncard
  tail : ∃ B : Sensitivity, IsGreatest (insert (0:ℝ) (exceptional T)) (B : ℝ) ∧
    ∃ n : ℕ, 0 < n ∧ ∃ (b : Fin n → ℝ → Valuation S)
      (x : Fin n → Valuation S) (q : Fin n → ChoiceProfile T.support),
      Sections T (Ioi (B : ℝ)) b ∧
      (∀ i, Converges T (fun β : Sensitivity => b i β) (x i) (q i)) ∧
      lsveSet T = range x ∧ (lsveSet T).Finite ∧ (lsveSet T).Nonempty ∧ lsveSet T ⊆ veSet T

theorem fixed_tree (T : ReducedTree S) : AllTrees T where
  fibers b := ⟨(sveSet_nonempty_isCompact T b).1,finite_all_fibers T b⟩
  upper := upperHemicontinuous_sveSet T
  dimension := graph_dimension T
  coordinates := graph_coordinate_dimension T
  components := finite_components T
  exceptional_levels := hyperbolicity_all_trees T
  continuation β _ hv hr := analytic_continuation T β hv hr
  count β hr := ⟨odd_count T β hr,(locally_constant_count T β hr).2⟩
  tail := high_branches T

theorem main_theorem_one (T : ReducedTree S) :
    AllTrees T ∧
    ∀ m : PositiveSimplex (Menu T.support),
      ∃ U ∈ _root_.residual (Incidence T.support → ℝ), volume Uᶜ = 0 ∧
        ∀ π ∈ U, GenericGraph ⟨T.support,table m π⟩ :=
  ⟨fixed_tree T,fun m => fixed_graph m⟩

end CQL.FoldIndex
