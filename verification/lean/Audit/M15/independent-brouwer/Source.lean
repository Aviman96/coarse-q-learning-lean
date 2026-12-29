module

public import CQL

/-! Independent mathematical requirements for X01 and its CQL clients. -/

@[expose] public section

noncomputable section

open CQL Set Filter
open scoped Topology

namespace CQL.Audit.M15.IndependentBrouwer

/-- X01 with continuity required only on the specified compact convex set. -/
def CompactConvexFixedPoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
    ∀ f : E → E, ContinuousOn f K → MapsTo f K K → ∃ x ∈ K, f x = x

/-- The same intrinsic problem with the map defined only on the compact set. -/
def SubtypeFixedPoint (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ K : Set E, K.Nonempty → IsCompact K → Convex ℝ K →
    ∀ f : K → K, Continuous f → ∃ x : K, f x = x

/-- Closed finite payoff boxes with independently collapsible coordinates. -/
def ClosedBoxFixedPoint (S : Type*) [Fintype S] : Prop :=
  ∀ l u : Valuation S, l ≤ u → ∀ f : Valuation S → Valuation S,
    ContinuousOn f (Icc l u) → MapsTo f (Icc l u) (Icc l u) →
    ∃ x ∈ Icc l u, f x = x

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

def FiniteFibers : Prop :=
  ∀ β : Sensitivity, (sveSet T β).Nonempty ∧ IsCompact (sveSet T β)

def JointAndNormalizedEquilibrium : Prop :=
  ∀ β : Sensitivity, ∃ v ∈ payoffBox T,
    IsSVE T β v ∧ IsSVEPair T β v (logitProfile T.support β v) ∧
    normalizedDrift T β v = 0 ∧ (v, propensity T β v) ∈ jointStateDomain S ∧
    jointDrift T β (v, propensity T β v) = 0

def LimitingFiber : Prop :=
  (lsveSet T).Nonempty ∧ IsCompact (lsveSet T) ∧
    Tendsto (fun β : Sensitivity => sSup ((fun v : Valuation S => Metric.infDist v (lsveSet T)) ''
      sveSet T β)) atTop (𝓝 0)

end CQL.Audit.M15.IndependentBrouwer
