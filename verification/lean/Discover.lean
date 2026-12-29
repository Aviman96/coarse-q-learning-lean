module
import CQL
meta import Lean.Elab.Command

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut pending := [`CQL]
  let mut seen : NameSet := {}
  while let moduleName :: rest := pending do
    pending := rest
    if seen.contains moduleName then continue
    seen := seen.insert moduleName
    if (`CQL).isPrefixOf moduleName || (`CQLConditional).isPrefixOf moduleName then
      logInfo m!"import all {moduleName}"
    let imports ← match env.getModuleIdx? moduleName with
      | some idx => pure env.header.moduleData[idx.toNat]!.imports
      | none => do
        let (data, _) ← readModuleData (← findOLean moduleName)
        pure data.imports
    for imp in imports do pending := imp.module :: pending
