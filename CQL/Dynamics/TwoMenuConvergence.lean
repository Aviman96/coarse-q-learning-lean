module

public import CQL.Dynamics.NormalizedLimits
public import CQL.Dynamics.TwoMenuNormalized

/-! December 24, Appendix C.6, lines 3982–3988 and 4020–4025,
physical p. 77. Normalized trajectory convergence. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace CQL

/-- Each forward solution of the normalized system converges to an SVE
when at most two class menus are supported. -/
theorem IsNormalizedTrajectoryOn.tendsto_twoMenus {S : Type*} [Fintype S] [DecidableEq S]
    {T : ReducedTree S} {β : Sensitivity} {v : ℝ → Valuation S}
    (hv : IsNormalizedTrajectoryOn T β v (Ici 0)) (h : T.support.menus.card ≤ 2) :
    ∃ p, IsSVE T β p ∧ Tendsto v atTop (𝓝 p) := by
  obtain ⟨p, hp, he⟩ := hv.isNormalizedChainSet.eq_singleton_of_twoMenus h
  exact ⟨p, hp, hv.tendsto_of_realTimeLimits_eq_singleton he⟩

end CQL
