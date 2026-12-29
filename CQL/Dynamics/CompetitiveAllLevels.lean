module

public import CQL.Equilibrium.CountableFibers
public import CQL.Dynamics.CompetitiveConvergence

/-!
# December C.1 and Main Theorem 3 for all finite sensitivities

The limiting equilibrium may depend on the trajectory. The statements
cover singular levels and arbitrary signs of the singleton premia.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
  {T : ReducedTree S} {β : Sensitivity}
  {v : ℝ → Valuation S} {z : ℝ → Valuation S × Valuation S}

theorem normalized_chain {K : Set (Valuation S)}
    (h : ConstantCompetitivePayoffs T) (hk : IsNormalizedChainSet T β K) :
    ∃ p, IsSVE T β p ∧ K = {p} :=
  normalized_singleton hk h (countable_sveSet T β)

theorem joint_chain {K : Set (Valuation S × Valuation S)}
    (h : ConstantCompetitivePayoffs T) (hk : IsJointChainSet T β K) :
    ∃ p, IsSVE T β p ∧ K = {(p,propensity T β p)} :=
  joint_singleton hk h (countable_sveSet T β)

theorem normalized_all (h : ConstantCompetitivePayoffs T)
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    ∃ p, IsSVE T β p ∧ Tendsto v atTop (𝓝 p) :=
  normalized_limit h (countable_sveSet T β) hv

theorem joint_all (h : ConstantCompetitivePayoffs T)
    (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    ∃ p, IsSVE T β p ∧ Tendsto z atTop (𝓝 (p,propensity T β p)) :=
  joint_limit h (countable_sveSet T β) hz

theorem convergent_all (h : ConstantCompetitivePayoffs T) (β : Sensitivity) :
    PointConvergent T β :=
  convergent h (countable_sveSet T β)

end CQL.Competitive
