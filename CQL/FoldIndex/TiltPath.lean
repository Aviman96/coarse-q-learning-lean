module

public import CQL.FoldIndex.Tilting
public import CQL.FoldIndex.Joint

/-!
# A path of admissible menu probabilities

Only the menu probabilities are varied. At the reference valuation the
change in the assessment is exactly the effect of changing sensitivity.
The path is the same for every state tested in a neighborhood.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

theorem mass_removes (h : MorseGraph T) (hv : IsSVE T β v) (hn : ¬ RegularAt T β v) :
    ¬ MassEssential T β v := by
  intro hp
  let P (t : ℝ) : Parameters T.support := table (tilted T β v t) T.parameters.payoff
  have ha : AnalyticAt ℝ (data ∘ P) (β:ℝ) :=
    (tilted_analytic T β v _).prod analyticAt_const
  have he : varyMass T (tilted T β v β) = T := by rw [tilted_at]; rfl
  apply path_test h hv hn (fun t => varyMass T (tilted T β v t)) he
    (analytic_along P _ ha β) (tilted_match T β v)
  exact fun U hu => (tilted_tendsto T β v).eventually (hp U hu)

theorem mass_iff (h : MorseGraph T) (hv : IsSVE T β v) :
    MassEssential T β v ↔ RegularAt T β v :=
  ⟨fun hp => Classical.byContradiction fun hn => mass_removes h hv hn hp,
    fun hr => (essential_of_index (index_of_regular hv hr)).mass_only⟩

end CQL.FoldIndex
