import Lean

/-!
# Axiom audit commands

* `#assert_proved d₁ d₂ …` fails unless each declaration depends only on `propext`,
  `Classical.choice`, `Quot.sound` and axioms in the namespace `GroupIso.Cited`. In particular it
  fails on `sorryAx`.
* `#assert_axioms d [a₁, …]` fails unless the axioms of `d` are exactly the listed ones.
* `#assert_proved_modulo d [s₁, …]` fails unless every axiom reachable from `d` without passing
  through one of the `sᵢ` is a core or cited axiom (in particular not `sorryAx`). It records that
  `d` is proved from the statements `sᵢ`, which may still be pending.
* `#assert_project_axioms_cited` fails if a module of the `GroupIso` library declares an axiom
  outside `GroupIso.Cited`.
* `#list_cited_axioms` prints every `GroupIso.Cited` axiom.
-/

namespace GroupIso.Audit

open Lean Elab Command

/-- The axioms of the logical core. -/
def coreAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- A cited result, declared as an axiom in `GroupIso.Cited`. -/
def isCited (n : Name) : Bool := (`GroupIso.Cited).isPrefixOf n

def axiomsOf (n : Name) : CommandElabM (Array Name) := collectAxioms n

elab "#assert_proved " ids:ident* : command => do
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let axs ← axiomsOf n
    let bad := axs.filter fun a => !(coreAxioms.contains a || isCited a)
    unless bad.isEmpty do
      throwErrorAt id m!"{n} depends on non-cited axioms {bad.toList}"

elab "#assert_axioms " id:ident " [" as:ident,* "]" : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let expected ← as.getElems.mapM fun a => liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let axs ← axiomsOf n
  let extra := axs.filter fun a => !expected.contains a
  let missing := expected.filter fun a => !axs.contains a
  unless extra.isEmpty && missing.isEmpty do
    throwErrorAt id m!"{n}: unexpected axioms {extra.toList}, missing axioms {missing.toList}"

/-- The axioms reachable from `root` through types and values of constants, without entering
the constants in `stops`. -/
def axiomsModulo (env : Environment) (root : Name) (stops : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut out : Array Name := #[]
  while h : 0 < todo.size do
    let n := todo.back
    todo := todo.pop
    if seen.contains n || stops.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    if let .axiomInfo _ := ci then out := out.push n
    for c in ci.type.getUsedConstants do todo := todo.push c
    if let some v := ci.value? (allowOpaque := true) then
      for c in v.getUsedConstants do todo := todo.push c
  return out

elab "#assert_proved_modulo " id:ident " [" ss:ident,* "]" : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let stops ← ss.getElems.mapM fun a => liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let bad := (axiomsModulo (← getEnv) n stops).filter fun a => !(coreAxioms.contains a || isCited a)
  unless bad.isEmpty do
    throwErrorAt id m!"{n}, modulo {stops.toList}, depends on non-cited axioms {bad.toList}"

/-- Axioms declared in modules of the `GroupIso` library. -/
def projectAxioms (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for (n, c) in env.constants.toList do
    if let .axiomInfo _ := c then
      if let some idx := env.getModuleIdxFor? n then
        if (`GroupIso).isPrefixOf (env.header.moduleNames[idx.toNat]!) then
          out := out.push n
  return out

elab "#assert_project_axioms_cited" : command => do
  let bad := (projectAxioms (← getEnv)).filter (!isCited ·)
  unless bad.isEmpty do
    throwError m!"axioms outside GroupIso.Cited: {bad.toList}"

elab "#list_cited_axioms" : command => do
  let axs := (projectAxioms (← getEnv)).qsort (·.toString < ·.toString)
  logInfo m!"{axs.size} cited axioms:\n{axs.toList}"

end GroupIso.Audit
