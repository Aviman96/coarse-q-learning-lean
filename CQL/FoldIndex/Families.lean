module

public import CQL.Folds.GenericFolds
public import CQL.Equilibrium.ContinuationFields
public import CQL.Degree.Persistence

/-!
# Four families of admissible perturbations

An open neighborhood is taken in the original valuation space. The
support is fixed, including in the joint family. Probabilities range
over the relative interior of the simplex.
-/

@[expose] public section
noncomputable section
namespace CQL.FoldIndex
open Folds Set Filter Regularity Regularity.Continuation
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {H : MenuSupport S}
    {T : ReducedTree S} {β : Sensitivity} {v : Valuation S}

def mass (T : ReducedTree S) : PositiveSimplex (Menu T.support) :=
  ⟨T.parameters.mass,T.parameters.mass_pos,T.parameters.sum_mass⟩

def varyMass (T : ReducedTree S) (m : PositiveSimplex (Menu T.support)) : ReducedTree S :=
  ⟨T.support,table m T.parameters.payoff⟩

def varyPayoff (T : ReducedTree S) (q : Incidence T.support → ℝ) : ReducedTree S :=
  ⟨T.support,{T.parameters with payoff := q}⟩

def JointEssential (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop :=
  ∀ U ∈ 𝓝 v, ∀ᶠ y : Point T.support in 𝓝 (T.parameters,β),
    ∃ w ∈ U, IsSVE (tree y) y.2 w

def SensitivityEssential (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop :=
  ∀ U ∈ 𝓝 v, ∀ᶠ b in 𝓝 β, ∃ w ∈ U, IsSVE T b w

def PayoffEssential (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop :=
  ∀ U ∈ 𝓝 v, ∀ᶠ q in 𝓝 T.parameters.payoff, ∃ w ∈ U, IsSVE (varyPayoff T q) β w

def MassEssential (T : ReducedTree S) (β : Sensitivity) (v : Valuation S) : Prop :=
  ∀ U ∈ 𝓝 v, ∀ᶠ m in 𝓝 (mass T), ∃ w ∈ U, IsSVE (varyMass T m) β w

theorem JointEssential.sensitivity (h : JointEssential T β v) :
    SensitivityEssential T β v := by
  intro U hu
  have ht : Tendsto (fun b => (T.parameters,b)) (𝓝 β) (𝓝 (T.parameters,β)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ht.eventually (h U hu)

theorem JointEssential.payoff (h : JointEssential T β v) : PayoffEssential T β v := by
  intro U hu
  exact ((continuous_payoffPoint T β).tendsto T.parameters.payoff).eventually (h U hu)

theorem JointEssential.mass_only (h : JointEssential T β v) : MassEssential T β v := by
  intro U hu
  have hc : Continuous (fun m => (table m T.parameters.payoff,β)) :=
    ((parametersHomeomorphProd T.support).symm.continuous.comp
      (continuous_id.prodMk continuous_const)).prodMk continuous_const
  exact (hc.tendsto (mass T)).eventually (h U hu)

theorem essential_of_index (hi : Degree.equilibriumIndex T β v ≠ 0) :
    JointEssential T β v :=
  fun _ hu => Degree.essential (H := T.support) (T.parameters,β) hi hu

theorem index_of_regular (hv : IsSVE T β v) (hr : RegularAt T β v) :
    Degree.equilibriumIndex T β v ≠ 0 := by
  rw [Degree.regular_rule T β hv hr]
  split <;> decide

end CQL.FoldIndex
