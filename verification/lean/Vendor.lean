module

import all FixedPoint.Common.ContinuousMap
import all FixedPoint.Common.Subdivision
import all FixedPoint.Common.EnclosingSimplex
import all FixedPoint.Common.Euclidean
import all FixedPoint.Common.NearestPoint
import all FixedPoint.Common.Sperner
import all FixedPoint.Brouwer.KKM
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let sources : Array Name := #[`FixedPoint.Common.ContinuousMap, `FixedPoint.Common.Subdivision,
    `FixedPoint.Common.EnclosingSimplex, `FixedPoint.Common.Euclidean, `FixedPoint.Common.NearestPoint,
    `FixedPoint.Common.Sperner, `FixedPoint.Brouwer.KKM]
  let upstream := env.header.moduleNames.filter fun n =>
    (`FixedPoint).isPrefixOf n || (`FixedPointChallenge).isPrefixOf n || (`FixedPointSolution).isPrefixOf n
  unless upstream.size == sources.size && sources.all upstream.contains do
    throwError "Unexpected external module closure {upstream}"
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁ do
    if let some idx := env.getModuleIdxFor? n then
      if sources.contains env.header.moduleNames[idx]! then
        names := names.push n
  unless !names.isEmpty do throwError "No external declarations found"
  for n in names.qsort Name.lt do
    let axioms := (← collectAxioms n).qsort Name.lt
    logInfo m!"{n}: {axioms.toList}"
    unless axioms.all allowed.contains do
      throwError "{n} uses additional axioms {axioms.toList}"
  logInfo m!"Checked {names.size} private-inclusive declarations in {upstream.size} external proof modules."

#check @Brouwer.KKM.exists_fixedPoint
#print axioms Brouwer.KKM.exists_fixedPoint
