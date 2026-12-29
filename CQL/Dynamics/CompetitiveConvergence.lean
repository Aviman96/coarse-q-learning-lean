module

public import CQL.Dynamics.CompetitiveJointChain
public import CQL.Dynamics.TwoMenuJoint
public import CQL.Equilibrium.BenchmarkUniqueness
public import CQL.Equilibrium.BenchmarkSpectrum

/-!
# Deterministic convergence at countable fibers

December 24, Main Theorem 3 and Appendix C.1. The countability
hypothesis is supplied here for regular benchmarks and for weakly
nonnegative premia. The full finite-level statements require its
removal.
-/

@[expose] public section
noncomputable section
namespace CQL.Competitive
open Regularity Set Filter
open scoped Topology
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {T : ReducedTree S} {β : Sensitivity} {b : S → ℝ}
  {v : ℝ → Valuation S} {z : ℝ → Valuation S × Valuation S}

theorem normalized_limit (h : ConstantCompetitivePayoffs T) (hc : (sveSet T β).Countable)
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) :
    ∃ p, IsSVE T β p ∧ Tendsto v atTop (𝓝 p) := by
  obtain ⟨p,hp,he⟩ := normalized_singleton hv.isNormalizedChainSet h hc
  exact ⟨p,hp,hv.tendsto_of_realTimeLimits_eq_singleton he⟩

theorem joint_limit (h : ConstantCompetitivePayoffs T) (hc : (sveSet T β).Countable)
    (hz : IsJointTrajectoryOn T β z (Ici 0)) :
    ∃ p, IsSVE T β p ∧ Tendsto z atTop (𝓝 (p,propensity T β p)) := by
  obtain ⟨p,hp,he⟩ := joint_singleton hz.isJointChainSet h hc
  exact ⟨p,hp,hz.tendsto_of_realTimeLimits_eq_singleton he⟩

theorem convergent (h : ConstantCompetitivePayoffs T) (hc : (sveSet T β).Countable) :
    PointConvergent T β :=
  pointConvergent_of_trajectories (fun _ => normalized_limit h hc) (fun _ => joint_limit h hc)

theorem regular_convergent (h : ConstantCompetitivePayoffs T) (hr : Regular T β) :
    PointConvergent T β :=
  convergent h (finite_of_regular T hr).countable

theorem nonnegative_singleton (hb : Benchmark T b) (hd : ∀ i, 0 ≤ premium T b i)
    (β : Sensitivity) : ∃ v, IsSVE T β v ∧ sveSet T β = {v} := by
  obtain ⟨p,hp,he⟩ := unique_nonnegative β T hb hd
  refine ⟨p,hp,?_⟩
  ext q
  exact ⟨fun h => he q h,fun h => (show q = p from h).symm ▸ hp⟩

theorem nonnegative_countable (hb : Benchmark T b) (hd : ∀ i, 0 ≤ premium T b i)
    (β : Sensitivity) : (sveSet T β).Countable := by
  obtain ⟨p,_,he⟩ := nonnegative_singleton hb hd β
  exact he.symm ▸ countable_singleton p

theorem nonnegative_convergent (hb : Benchmark T b) (hd : ∀ i, 0 ≤ premium T b i)
    (β : Sensitivity) : PointConvergent T β :=
  convergent ((benchmark_iff T).mpr ⟨b,hb⟩) (nonnegative_countable hb hd β)

theorem nonnegative_attractor (hb : Benchmark T b) (hd : ∀ i, 0 ≤ premium T b i)
    (β : Sensitivity) :
    ∃ p, IsSVE T β p ∧ (∀ r, IsSVE T β r → r = p) ∧
      (∀ w, IsNormalizedTrajectoryOn T β w (Ici 0) → Tendsto w atTop (𝓝 p)) ∧
      (∀ w, IsJointTrajectoryOn T β w (Ici 0) →
        Tendsto w atTop (𝓝 (p,propensity T β p))) := by
  obtain ⟨p,hp,he⟩ := unique_nonnegative β T hb hd
  have h := (benchmark_iff T).mpr ⟨b,hb⟩
  have hc := nonnegative_countable hb hd β
  refine ⟨p,hp,he,?_,?_⟩
  · intro w hw
    obtain ⟨q,hq,hl⟩ := normalized_limit h hc hw
    exact he q hq ▸ hl
  · intro w hw
    obtain ⟨q,hq,hl⟩ := joint_limit h hc hw
    exact he q hq ▸ hl

end CQL.Competitive
