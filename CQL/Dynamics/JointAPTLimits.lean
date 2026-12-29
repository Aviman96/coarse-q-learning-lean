module

public import CQL.Dynamics.JointSemiflow
public import CQL.Math.APTInternalChains

/-! ## Limit sets of paths tracking the actual joint flow

Deterministic limit-set step of Proposition A.5, Appendix lines 328–330 and
379–382. Admissible frequencies are relative to the true mass-one simplex.
-/

@[expose] public section
open Set Filter
namespace CQL
variable {S : Type*} [Fintype S] [DecidableEq S]

theorem jointFlow_compact_limit_properties (T : ReducedTree S) (β : Sensitivity)
    {Z : ℝ → Valuation S × Valuation S} {K : Set (Valuation S × Valuation S)}
    (hK : IsCompact K) (hD : K ⊆ jointStateDomain S) (he : ∀ᶠ t in atTop, Z t ∈ K)
    (hZ : ContinuousOn Z (Ici 0)) (htrack : TracksAllWindows (jointFlow T β) Z) :
    (realTimeLimits Z).Nonempty ∧ IsCompact (realTimeLimits Z) ∧ IsConnected (realTimeLimits Z) ∧
      realTimeLimits Z ⊆ jointStateDomain S ∧
      (∀ t ≥ 0, jointFlow T β t '' realTimeLimits Z = realTimeLimits Z) ∧
      InternallyChainTransitive (jointFlow T β) (realTimeLimits Z) := by
  obtain ⟨hn,hc,hconn,hsub,hi,hict⟩ := htrack.compact_limit_properties hK he hZ
    (fun b => jointFlow_continuousOn_compact T β b hK hD)
  exact ⟨hn,hc,hconn,hsub.trans hD,hi,hict⟩

end CQL
