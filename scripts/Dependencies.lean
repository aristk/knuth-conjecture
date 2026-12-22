import KnuthConjecture
import Lean

/-!
Run `lake env lean scripts/Dependencies.lean > dependencies.tsv` after building.
Each row gives a project declaration reached from a public theorem and one
predecessor on a shortest path to it. The root is its own predecessor.
Dependencies include both the statement and the body of each declaration.
This lists the proofs to inspect. The axiom check is in `Audit.lean`.
-/

set_option autoImplicit false

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  IO.println "root\tmodule\tdeclaration\tused_by"
  for root in [`KnuthConjecture.knuth, `KnuthConjecture.conjecture] do
    unless env.contains root do throwError "Unknown theorem {root}"
    let mut seen : NameSet := {}
    let mut level := #[(root, root)]
    while !level.isEmpty do
      let mut next := #[]
      for (name, parent) in level do
        if seen.contains name then continue
        seen := seen.insert name
        let some idx := env.getModuleIdxFor? name | continue
        let mod := env.header.moduleNames[idx.toNat]!
        unless (`KnuthConjecture).isPrefixOf mod do continue
        let some info := env.find? name | throwError "Cannot inspect {name} in {mod}"
        IO.println s!"{root}\t{mod}\t{name}\t{parent}"
        for dep in info.getUsedConstantsAsSet do
          unless seen.contains dep do
            next := next.push (dep, name)
      level := next
