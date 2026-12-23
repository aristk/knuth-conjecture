import KnuthConjecture
import Lean

/-!
Run with `lake env lean scripts/Audit.lean`. Check the transitive axiom
dependencies of all declarations in the imported project modules. The
example statements also test the types readers are likely to use.
-/

set_option autoImplicit false

open KnuthConjecture

example (n r : Nat) : Minimum n r (predicted n r) := conjecture n r

example {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    complexity n r = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) :=
  knuth hn r

-- State the circuit and Hamming-weight conditions directly at the public boundary.
example {n : Nat} (hn : 3 ≤ n) (r : Nat) (C : B2Circuit) (phase : Bool)
    (wf : C.WF) (inputs : OnInputs n C)
    (computes : ∀ x : Fin n → Bool,
      xor (C.output (extend x)) phase = decide ((List.finRange n).countP x % 3 = r % 3)) :
    3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) ≤ C.gates.length := by
  rw [← knuth hn r]
  exact (complexity_spec n r).lower C phase ⟨wf, inputs, computes⟩

-- The matching circuit can return the test directly, with no final negation.
example {n : Nat} (hn : 3 ≤ n) (r : Nat) :
    ∃ C : B2Circuit, C.WF ∧ OnInputs n C ∧
      (∀ x : Fin n → Bool,
        C.output (extend x) = decide ((List.finRange n).countP x % 3 = r % 3)) ∧
      C.gates.length = 3 * n - 5 - (if (n + r) % 3 = 0 then 1 else 0) := by
  obtain ⟨C, hw, hl, hc⟩ := KnuthUpper.upper_witness n r hn
  obtain ⟨D, hd, he⟩ := realizes_of_stream (b := false) (n := n) (r := r)
    hw (by simpa using hc)
  exact ⟨D, hd.wf, hd.inputs, fun x => (Bool.xor_false _).symm.trans (hd.computes x), he.trans hl⟩

example : KnuthEquality.Knuth := conjecture_iff.mp conjecture

example : KnuthNet.MainStep := KnuthNet.main_step

example {n : Nat} (hn : 3 ≤ n) : KnuthMenu.KLower n :=
  lower_of_main KnuthNet.main_step hn

example (h : KnuthNet.MainStep) : Conjecture := conjecture_of_main h

example {σ : State145} (h : Inst37 σ) : KnuthNet.RankClaims σ :=
  KnuthNet.main_step.claims h

-- Chapter 1 recovers the port and obstruction conclusions on the original network.
open KnuthMatrix KnuthChart KnuthEquality KnuthNet in
example {σ : State145} (h : Inst37 σ) :
    Lower σ ∧ Paid σ ∧ FullRank σ ∧
    ∀ n a, Fit σ n → Basic n → Reads σ n a →
      16 ≤ phi11 σ → phi11 σ = (n.price : Int) + 6 →
      (Aligned σ ∧ Ports σ n a) ∧
      (Balanced σ → LA n ∨ ∃ X A B, Fragment σ n a X A B) :=
  manuscript h

-- Chapter 2, §1. With any a in the support as origin, the translated directions span L_X.
open SignPairs in
example {n : Nat} {c : List Bool → Int} (hN : Never3_145 n c)
    {a : List Bool} (ha : a ∈ support n c) :
    3 * rank37 n (shift145 a c) ≤ supp145 n c + 2 := by
  refine affine_dimension_bound hN _ (greedy_freqs_length37 n (shift145 a c))
    (greedy_freqs_indep37 n _) ?_
  intro b hb
  obtain ⟨hl, _, hc⟩ := (mem_freqs37 n _ b).mp (greedy_freqs_mem37 n _ b hb)
  have he := hl.trans (row_length ha).symm
  have hm := mem_allMasks_iff145.mpr ((length_xorM145 he).trans hl)
  exact ⟨xorM145 b a, mem_support.mpr ⟨hm, hc⟩, a, ha, xor_xor145 b a he⟩

-- Chapter 2, §3. These bounds on Q also hold with redundant coordinates.
example (n : Nat) (c : List Bool → Int) (q : List Bool) (hq : q.length = n)
    (hq0 : q ≠ zerosM145 n) (b : Bool)
    (hacc : ∀ y ∈ allMasks n, spec145 n c y % 3 = 0 ↔ xor b (dotB q y) = true) :
    Q37 n c ≤ 8 ∧ (c (zerosM145 n) % 3 ≠ 0 → Q37 n c ≤ 4) := by
  have h := affine_ext_bound n c _ (greedy_freqs_length37 n c)
    (greedy_freqs_indep37 n c)
    (fun u hu => ((mem_freqs37 n c u).mp (greedy_freqs_mem37 n c u hu)).2.2)
    q hq b (fun e => hq0 e.1) hacc
  unfold Q37 rank37
  split at h <;> omega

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
