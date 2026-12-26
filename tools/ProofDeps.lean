import Lean

/-! Extract the direct project references of the 1020 modules of this distribution.
The first argument is modules.txt from a checked replay. The second is an output path.
Each JSON row is [full name, type, body, structural]. Reference arrays use zero-based
row indices. Structural edges are those added by ConstantInfo.getUsedConstantsAsSet
for declarations with no value. No project declaration is created or postulated.
-/
set_option autoImplicit false
open Lean

private def ids (index : Std.HashMap Name Nat) (ns : Array Name) : Array Nat :=
  (ns.filterMap (fun n => index[n]?)).qsort (· < ·)

def main (args : List String) : IO Unit := do
  let [path, dest] := args | throw <| IO.userError "expected modules.txt and output file"
  initSearchPath (← findSysroot)
  let modules := ((← IO.FS.lines path)).map String.toName
  let wanted := Std.HashSet.ofArray modules
  unless wanted.size == 1020 do throw <| IO.userError "expected 1020 project modules"
  let env ← importModules (modules.map fun m => {module := m}) {}
  let mut names : Array (String × Name) := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if wanted.contains m then
      for n in data.constNames do
        let some i := env.getModuleIdxFor? n | continue
        if env.header.moduleNames[i.toNat]! == m then
          names := names.push (n.toString, n)
  names := names.qsort fun a b => a.1 < b.1
  let mut index : Std.HashMap Name Nat := {}
  for (_, n) in names, k in [:names.size] do
    if index.contains n then throw <| IO.userError s!"duplicate {n}"
    index := index.insert n k
  let mut rows := #[]
  for (s,n) in names do
    let some ci := env.find? n | throw <| IO.userError s!"missing declaration {s}"
    let ty := ids index ci.type.getUsedConstants
    let value := ci.value? (allowOpaque := true)
    if ci.isTheorem && value.isNone then throw <| IO.userError s!"proof unavailable {s}"
    let body := ids index ((value.map Expr.getUsedConstants).getD #[])
    let structural := if value.isSome then #[] else
      (ids index ci.getUsedConstantsAsSet.toList.toArray).filter fun k => !ty.contains k
    rows := rows.push (Json.arr #[toJson s, toJson ty, toJson body, toJson structural])
  IO.FS.writeFile dest ((Json.arr rows).compress ++ "\n")
  IO.println s!"Extracted {rows.size} declarations in {wanted.size} modules."
