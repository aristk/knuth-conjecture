import KnuthConjecture
import Lean

/-!
Run with `lake env lean scripts/Audit.lean`. Check the transitive axiom
dependencies of all declarations in the imported project modules. The
example statements also test the types readers are likely to use.
-/

set_option autoImplicit false

open KnuthConjecture

example (n r : Nat) : 3 * n ≤ complexity n r + 11 ∧ complexity n r ≤ predicted n r :=
  bounds n r

example {n : Nat} (h : n ≤ 6) (r : Nat) : Minimum n r (predicted n r) :=
  complexity_eq_iff.mp (exact_small h r)

example : Minimum 7 2 15 := seven_critical 2 rfl

example : Conjecture ↔ ∀ (n : Nat) (c : Circuit), ¬ Candidate n c :=
  conjecture_iff_no_candidate

example (h : KnuthNet.NetworkStep) : Conjecture := conjecture_of_network h

example (h : KnuthNet.Remaining) : Conjecture := conjecture_of_network h.network

example {σ : State145} (h : Inst37 σ) (hd : σ.Fp.length ≤ 5) :
    KnuthNet.Lower σ ∧ KnuthNet.Sharp σ :=
  KnuthNet.joint_five h hd

example {σ : State145} (h : Inst37 σ) (hd : σ.Fp.length ≤ 6) :
    KnuthNet.Lower σ ∧ KnuthNet.HitStep σ :=
  ⟨KnuthNet.lower_six h hd, KnuthNet.hit_six h hd⟩

example {σ : State145} (h : Inst37 σ) (ih : KnuthNet.Below KnuthNet.Lower σ)
    (hp : phi11 σ ≤ 24) : KnuthNet.Lower σ :=
  KnuthNet.lower_short_step h ih hp

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`KnuthConjecture).isPrefixOf mod do continue
    count := count + 1
    if info.isTheorem then theorems := theorems + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "{mod} declaration {name} depends on disallowed axiom {ax}"
  if theorems == 0 then throwError "No project theorems were checked"
  logInfo m!"Checked {count} project declarations including {theorems} theorems."
