import Lean.Replay
import Lean.Util.Path
import Lean.Util.FoldConsts

/- Individual diagnostic imports under the module system.
A theorem under a fresh name asks the kernel to check the original type
and proof again. Its source mutual list must be a singleton, and the only
two affected fields are the name and that list. Each experiment starts
from its own imported prefix, with no accumulation of test declarations. -/

open Lean

/- The stored records can share expressions modulo alpha equivalence.
For a kernel readback compare each entry to its own input with binder
names and annotations present. Duplicate sites may still differ under
this finer test and each duplicate is resubmitted separately. -/
def exactRecord (a b : ConstantInfo) : Bool := Id.run do
  unless a == b && Expr.equal a.type b.type do return false
  match a.value? (allowOpaque := true), b.value? (allowOpaque := true) with
  | none, none => pure ()
  | some l, some r => unless Expr.equal l r do return false
  | _, _ => return false
  if let .recInfo left := a then
    let .recInfo right := b | return false
    unless left.rules.length == right.rules.length do return false
    for l in left.rules, r in right.rules do
      unless Expr.equal l.rhs r.rhs do return false
  return true

def sameRecord (stored : Option ConstantInfo) (ci : ConstantInfo) : Bool :=
  if let some given := stored then exactRecord given ci else false


def oneOwner (m : Name) (targets : List String) : IO Unit := do
  let f ← IO.FS.realPath (← findOLean m)
  let rel := modToFilePath ".lake/build/lib/lean" m "olean"
  unless (← IO.FS.realPath rel) == f do throw <| IO.userError s!"unexpected path {m}"
  let parts ← readModuleDataParts #[f,OLeanLevel.server.adjustFileName f,OLeanLevel.private.adjustFileName f]
  let #[(pub, _), (srv, _), (full, _)] := parts | throw <| IO.userError s!"parts {m}"
  unless pub.isModule && srv.isModule && full.isModule && pub.imports == full.imports &&
      pub.imports == srv.imports do throw <| IO.userError s!"header {m}"
  let mut selected := #[]
  for name in targets do
    let #[.thmInfo th] := pub.constants.filter (fun v => toString v.name == name) |
      throw <| IO.userError s!"missing or multiple {name}"
    let n := th.name
    unless isPrivateName n && n.getString! == "eq_1" && th.all == [n] do
      throw <| IO.userError s!"unexpected theorem kind {n}"
    for d in #[srv,full] do
      let #[ci] := d.constants.filter (·.name == n) | throw <| IO.userError s!"site {n}"
      unless exactRecord ci (.thmInfo th) do throw <| IO.userError s!"mismatch {n}"
    selected := selected.push th
  for all in #[false,true] do
    let env ← importModules #[{module := m, importAll := all}] {}
      (trustLevel := 0) (loadExts := false) (level := .exported)
    let k := env.toKernelEnv
    let some imp := env.header.modules.find? (·.module == m) | throw <| IO.userError "owner"
    unless imp.importAll == all && imp.hasData && env.header.isModule &&
        env.header.trustLevel == 0 do throw <| IO.userError s!"unexpected owner flags {m}"
    IO.println s!"IMPORT {m} {all} {env.header.modules.size} modules"
    for th in selected do
      let n := th.name
      let fresh := .str n "supplementalCheck"
      unless sameRecord (k.find? n) (.thmInfo th) && (k.find? fresh).isNone do
        throw <| IO.userError s!"lookup {n}"
      let missingType := th.type.getUsedConstants.filter (fun a => (k.find? a).isNone)
      let missingValue := th.value.getUsedConstants.filter (fun a => (k.find? a).isNone)
      for dep in missingType do IO.println s!"TYPE {all} {n} {dep}"
      for dep in missingValue do IO.println s!"PROOF {all} {n} {dep}"
      let candidate := {th with name := fresh, all := [fresh]}
      unless exactRecord (.thmInfo th) (.thmInfo {candidate with name := n, all := [n]}) do
        throw <| IO.userError s!"unexpected term change {n}"
      match k.addDeclCore 200000000 8192 (.thmDecl candidate) none with
      | .ok result =>
        unless all && missingType.isEmpty && missingValue.isEmpty &&
            sameRecord (result.find? fresh) (.thmInfo candidate) do
          throw <| IO.userError s!"unexpected success {n}"
        IO.println s!"ACCEPT {all} {n}"
      | .error (.unknownConstant _ x) =>
        unless !all && missingType.contains x do throw <| IO.userError s!"unpredicted missing {x} at {n}"
        IO.println s!"REJECT {all} {n} {x}"
      | .error ex => throw <| IO.userError (← ex.toMessageData {} |>.toString)
  IO.println s!"TESTED {m} {selected.size} equations"

def main (args : List String) : IO Unit := do
  let m :: names := args | throw <| IO.userError "missing owner"
  unless !names.isEmpty && names.eraseDups == names do throw <| IO.userError "equation names"
  initSearchPath (← findSysroot)
  oneOwner m.toName names
