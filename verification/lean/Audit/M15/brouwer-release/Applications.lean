module

import CQL
import Audit.M15.«independent-brouwer».Source

/-! Release adapters for the independent, pre-adoption November source contracts. -/

noncomputable section

open CQL Set Filter
open scoped Topology

namespace CQL.Audit.M15.BrouwerRelease

variable {S : Type*} [Fintype S] [DecidableEq S] (T : ReducedTree S)

/-- A.2.p5. The same witness gives an SVE and zeros of both fields in the stated domains. -/
theorem appendixA2 : IndependentBrouwer.JointAndNormalizedEquilibrium T :=
  exists_joint_normalized_equilibrium T

/-- B.1.p1 and Main.Th1.p1. -/
theorem finiteFibers : IndependentBrouwer.FiniteFibers T := sveSet_nonempty_isCompact T

/-- B.1.p6 and B.1.p8. -/
theorem limitingFiber : IndependentBrouwer.LimitingFiber T := lsveSet_nonempty_isCompact_and_tendsto T

example : (veSet T).Nonempty := (limitingFiber T).1.mono (lsveSet_subset_veSet T)

#print axioms appendixA2
#print axioms finiteFibers
#print axioms limitingFiber

end CQL.Audit.M15.BrouwerRelease
