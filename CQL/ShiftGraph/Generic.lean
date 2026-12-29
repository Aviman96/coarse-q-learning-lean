module

public import CQL.ShiftGraph.Projection
public import CQL.ShiftGraph.Translate

/-!
# A common tail on a payoff ray

Fix the menu law and the direction before taking the generic set.
There is one finite exceptional set for the fold test and the
separation test together. Each good magnitude controls all levels.
-/

@[expose] public section
noncomputable section
namespace CQL.ShiftGraph
open CQL.RealExp CQL.Folds CQL.Critical Set Filter MeasureTheory
open scoped NNReal Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    (m : PositiveSimplex (Menu H)) (π d : Incidence H → ℝ)

theorem Valid.graph {T : ReducedTree S} (h : Valid T) : GenericGraph T :=
  ⟨Good.morse h.1,fun _ => distinct_levels h.2⟩

theorem finite_at_baseline (hu : π ∈ baselineSet m d) : (failures m π d).Finite :=
  finite_failures m π d (baseline_mem m d hu)

theorem tail (hu : π ∈ baselineSet m d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ≥0, B < (t:ℝ) → GenericGraph (along m π d t) := by
  obtain ⟨B,hB⟩ := (finite_at_baseline m π d hu).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro t ht
  apply Valid.graph
  by_contra hn
  have he : (t:ℝ) ∈ failures m π d := ⟨t,rfl,hn⟩
  exact ht.not_ge ((hB he).trans (le_max_left _ _))

theorem generic_ray (hc : GraphConnected H) :
    ∃ U ∈ _root_.residual (Incidence H → ℝ), volume Uᶜ = 0 ∧
      ∀ p ∈ U, (failures m p d).Finite ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ≥0, B < (t:ℝ) → GenericGraph (along m p d t) :=
  ⟨baselineSet m d,baseline_residual m d hc,baseline_null m d hc,
    fun p hp => ⟨finite_at_baseline m p d hp,tail m p d hp⟩⟩

end CQL.ShiftGraph
