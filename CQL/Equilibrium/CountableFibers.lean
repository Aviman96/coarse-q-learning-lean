module

public import CQL.Equilibrium.ScaledAlgebraic
public import CQL.Math.LogField
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Countability at every finite sensitivity

No regularity, genericity, nonsingularity or assumption about the
signs of payoffs. This is a sufficient substitute for the finiteness
input in the December C.1 proof. The stronger finiteness conclusion
in B.1(i) is a separate question.
-/

namespace CQL

public theorem countable_sveSet {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) : (sveSet T β).Countable :=
  ExpTangent.countable_of_obstruction T β (ExpTangent.field_obstruction S)

/-- In particular, a nonconstant continuous equilibrium arc cannot have
fixed sensitivity. The statement even excludes nonsmooth continua. -/
public theorem isTotallyDisconnected_sveSet {S : Type*} [Fintype S] [DecidableEq S]
    (T : ReducedTree S) (β : Sensitivity) : IsTotallyDisconnected (sveSet T β) :=
  (countable_sveSet T β).isTotallyDisconnected

end CQL
