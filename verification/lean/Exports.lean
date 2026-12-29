module

import CQL
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Inspect the transitive axiom footprint of declarations from the CQL modules
reachable through the unconditional release root. Run after building the release. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, _) in env.constants.map₁ do
    if let some idx := env.getModuleIdxFor? name then
      let origin := env.header.moduleNames[idx]!
      if (`CQL).isPrefixOf origin || (`CQLConditional).isPrefixOf origin then
        names := names.push name
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names.qsort Name.lt do
    let dependencies := (← collectAxioms name).qsort Name.lt
    logInfo m!"{name}: {dependencies.toList}"
    let unexpected := dependencies.filter fun ax => !permitted.contains ax
    unless unexpected.isEmpty do
      logError m!"{name} uses additional axioms: {unexpected.toList}"
  logInfo m!"Checked {names.size} imported CQL declarations."
