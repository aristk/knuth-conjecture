import KnuthConjecture.Network.TableSearch
import KnuthConjecture.Network.SignSum

set_option autoImplicit false
set_option exponentiation.threshold 2048

/-! # Evaluating a signed list on a table of inputs -/

namespace KnuthNet.TableSearch

open KnuthMatrix KnuthChart

/-- Each column contains two blocks. In the first the left row varies
    fastest, in the second the right row varies slowest. Soundness only
    needs that each row is realizable. -/
def column (j : Nat) : Nat :=
  let stripe (n : Nat) := (2^1024 - 1) / (2^(2^n) + 1) * 2^(2^n)
  stripe j ||| (stripe (j+5) <<< 1024)

def neg (a : Bool) (x : Nat) := if a then (2^2048-1) ^^^ x else x

def codeXor : List Nat → Nat
  | [] => 0
  | u :: L => u ^^^ codeXor L

theorem codeXor_bit (L : List Nat) (f : Nat → Nat) (i : Nat) :
    (codeXor (L.map f)).testBit i = parityOver L (fun j => (f j).testBit i) := by
  induction L with
  | nil => simp [codeXor, parityOver]
  | cons u L ih => simp only [List.map_cons, codeXor, Nat.testBit_xor, ih, parityOver, List.foldr_cons]

theorem neg_bit (a : Bool) (x i : Nat) (hi : i < 2048) :
    (neg a x).testBit i = xor a (x.testBit i) := by
  cases a
  · simp [neg]
  change ((2^2048-1) ^^^ x).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

/-- Add one sign to each residue in parallel. -/
def residues : List Nat → Nat × Nat × Nat
  | [] => (2^2048-1, 0, 0)
  | x :: L =>
    let r := residues L
    let choose (a b : Nat) := b ^^^ (x &&& (a ^^^ b))
    (choose r.2.1 r.2.2, choose r.2.2 r.1, choose r.1 r.2.1)

private theorem choose_bit (x a b i : Nat) :
    (b ^^^ (x &&& (a ^^^ b))).testBit i = if x.testBit i then a.testBit i else b.testBit i := by
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
  cases x.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

def total (L : List Nat) (i : Nat) : Int := (L.map fun x => signZ (x.testBit i)).sum

theorem residues_bit (L : List Nat) (i : Nat) (hi : i < 2048) :
    ((residues L).1.testBit i = true ↔ total L i % 3 = 0) ∧
    ((residues L).2.1.testBit i = true ↔ total L i % 3 = 1) ∧
    ((residues L).2.2.testBit i = true ↔ total L i % 3 = 2) := by
  induction L with
  | nil =>
    rw [residues, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    simp [total]
  | cons x L ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [show total (x :: L) i = signZ (x.testBit i) + total L i by simp [total]]
    simp only [residues, choose_bit]
    cases h : x.testBit i <;> simp only [signZ, Bool.false_eq_true, ite_false, ite_true,
      h0, h1, h2] <;> omega

/-- After possibly complementing all signs the bias is zero or one. -/
def indicator (c : Bool) (L : List Nat) := if c then (residues L).2.2 else (residues L).1

def goal (c : Bool) (L : List Nat) := diff (indicator c L) &&& (2^1024-1)

theorem indicator_bit (c : Bool) (L : List Nat) (i : Nat) (hi : i < 2048) :
    (indicator c L).testBit i = true ↔ ((if c then 1 else 0) + total L i) % 3 = 0 := by
  obtain ⟨h0, _, h2⟩ := residues_bit L i hi
  cases c <;> simp [indicator, h0, h2] <;> omega

def samples {D : Domain} {s : Sig} (c : Bool) (L : List Nat)
    (e : Nat → Bits) (he : ∀ i, D (e i))
    (hs : ∀ i, i < 2048 → (s (e i) = true ↔ ((if c then 1 else 0) + total L i) % 3 = 0)) :
    Samples D s (goal c L) where
  row := e
  valid := he
  required i h := by
    change ((indicator c L ^^^ (indicator c L >>> 1024)) &&& (2^1024-1)).testBit i = true at h
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true_iff,
      decide_eq_true_eq, Nat.testBit_xor, Nat.testBit_shiftRight] at h
    have eq (j) (hj : j < 2048) : (indicator c L).testBit j = s (e j) :=
      Bool.eq_iff_iff.mpr ((indicator_bit c L j hj).trans (hs _ hj).symm)
    exact ⟨h.2, by rw [← eq _ (by omega), ← eq _ (by omega)]; exact bne_iff_ne.mp h.1⟩

#print axioms samples

end KnuthNet.TableSearch
