import Lean.Replay
import Lean.Util.FoldConsts

/-! Kernel replay of a theorem and every constant in its transitive proof,
including external libraries. Inductive families, constructors and recursor
rules are included as a unit when required by the kernel. -/

open Lean

private def needed (ci : ConstantInfo) : NameSet := Id.run do
  let mut refs := ci.getUsedConstantsAsSet
  match ci with
  | .inductInfo v =>
    for d in v.all do refs := refs.insert d
    for d in v.ctors do refs := refs.insert d
  | .ctorInfo v => refs := refs.insert v.induct
  | .recInfo v =>
    for d in v.all do refs := refs.insert d
    for r in v.rules do refs := (refs ++ r.rhs.getUsedConstantsAsSet).insert r.ctor
  | .quotInfo _ => refs := refs.insert `Eq
  | _ => pure ()
  return refs

def main (args : List String) : IO Unit := do
  let moduleName :: roots := args | throw <| IO.userError "Expected a module and its theorem names"
  if roots.isEmpty then throw <| IO.userError "No theorem requested"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := moduleName.toName }] {}
  let kernel := env.toKernelEnv
  let mut queue := roots.toArray.map String.toName
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : NameSet := {}
  let mut index := 0
  let mut seen := NameSet.ofArray queue
  while index < queue.size do
    let name := queue[index]!
    index := index + 1
    let some ci := kernel.find? name | throw <| IO.userError s!"Missing dependency {name}"
    if ci.isPartial || ci.isUnsafe then throw <| IO.userError s!"Kernel-skipped dependency {name}"
    if let .axiomInfo _ := ci then
      unless allowed.contains name do throw <| IO.userError s!"Unapproved axiom {name}"
      axioms := axioms.insert name
    constants := constants.insert name ci
    for dep in needed ci do
      unless seen.contains dep do
        seen := seen.insert dep
        queue := queue.push dep
  let output ← IO.getStdout
  output.putStrLn s!"Collected {constants.size} transitive kernel declarations"
  output.putStrLn s!"Axioms in the actual terms: {axioms.toArray.qsort Name.lt}"
  output.flush
  let base ← mkEmptyEnvironment
  for (n, _) in base.constants do
    throw <| IO.userError s!"Unexpected initial kernel constant {n}"
  let checked ← base.replay constants
  for root in roots do
    let name := root.toName
    let some (.thmInfo got) := checked.toKernelEnv.find? name
      | throw <| IO.userError s!"The kernel did not produce theorem {name}"
    let some (.thmInfo original) := kernel.find? name
      | throw <| IO.userError s!"Input is not a theorem {name}"
    unless got.type.equal original.type do throw <| IO.userError s!"Different theorem type {name}"
    if name == `ChaplyginBlowup.theorem11_on_actual_positive_history &&
        !(got.type.equal (mkConst `ChaplyginBlowup.Theorem11)) then
      throw <| IO.userError "Public type differs from the locked Theorem11"
    output.putStrLn s!"Replayed into the empty kernel: {name}"
    output.flush
