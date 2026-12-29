import CQL.ExponentialLearning.Counts
import Lean.Elab.Command
import Lean.Util.ForEachExpr

open Lean Elab Command CQL.ExponentialLearning

namespace CountsDiagnostic

def links (ci : ConstantInfo) : Array Name := Id.run do
  let t := ci.type.getUsedConstants
  match ci with
  | .quotInfo _ => return #[]
  | .inductInfo v => return v.ctors.toArray ++ t
  | .thmInfo v => return t ++ v.value.getUsedConstants
  | .defnInfo v => return t ++ v.value.getUsedConstants
  | .opaqueInfo v => return t ++ v.value.getUsedConstants
  | .ctorInfo _ | .axiomInfo _ | .recInfo _ => return t

/-- Verify a path again using a different expression visitor. -/
def verifyEdge (ci : ConstantInfo) (target : Name) : IO String := do
  if let .inductInfo v := ci then
    if v.ctors.contains target then return "constructor"
  for (tag, e?) in [("type", some ci.type), ("body", ci.value? (allowOpaque := true))] do
    if let some e := e? then
      let hit ← IO.mkRef false
      e.forEach fun t => do
        match t with
        | .const c _ | .proj c _ _ => if c == target then hit.set true
        | _ => pure ()
      if ← hit.get then return tag
  throw <| IO.userError s!"edge unconfirmed {ci.name} to {target}"

def search (k : Kernel.Environment) (root : Name) (expected : Array Name) : IO Unit := do
  let mut queue := #[root]
  let mut i := 0
  let mut paths : Std.HashMap Name (List Name) := ∅
  paths := paths.insert root [root]
  let mut axioms : Array Name := #[]
  let mut edges := 0
  let mut priv := 0
  while i < queue.size do
    let n := queue[i]!
    i := i+1
    let some ci := k.find? n | throw <| IO.userError s!"absent {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"bad dependency {n}"
    if isPrivateName n then priv := priv + 1
    if ci.isAxiom then axioms := axioms.push n
    let prev := paths[n]!
    for child in links ci do
      edges := edges + 1
      if !paths.contains child then
        paths := paths.insert child (child :: prev)
        queue := queue.push child
  IO.println s!"SEARCH {root} names {i} references {edges} private names {priv} axioms {axioms.qsort Name.lt}"
  for a in axioms.qsort Name.lt do
    let chain := paths[a]!.reverse
    IO.println s!"PATH {chain}"
    for (x,y) in chain.zip (chain.drop 1) do
      let some ci := k.find? x | throw <| IO.userError "missing"
      let tag ← verifyEdge ci y
      IO.println s!"EDGE {x} {tag} {y}"
  unless axioms.qsort Name.lt == expected do throw <| IO.userError s!"unexpected dependencies {root}"

run_cmd do
  let env ← getEnv
  let k := env.toKernelEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  search k ``Nat #[]
  search k ``Classical.choice #[``Classical.choice]
  for n in #[``Counts, ``Counts.ctorIdx] do
    search k n allowed

end CountsDiagnostic
