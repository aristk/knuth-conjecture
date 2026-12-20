import KnuthConjecture.Foundations.ModInSkn

/-!
# Hamming weight and residues modulo three

The public problem uses exactly `n` input bits. Internally, gate indices are
natural numbers. Extending an input by zero and taking an initial segment
connect the two conventions.
-/

set_option autoImplicit false

namespace KnuthConjecture

abbrev Bits (n : Nat) := Fin n → Bool

def extend {n : Nat} (x : Bits n) : Nat → Bool :=
  fun i => if h : i < n then x ⟨i, h⟩ else false

def first (n : Nat) (x : Nat → Bool) : Bits n := fun i => x i.val

def weight {n : Nat} (x : Bits n) : Nat :=
  (List.finRange n).countP x

def mod3 (n r : Nat) (x : Bits n) : Bool :=
  decide (weight x % 3 = r % 3)

theorem mod3_iff {n r : Nat} (x : Bits n) :
    mod3 n r x = true ↔ weight x % 3 = r % 3 := by
  simp [mod3]

#print axioms mod3_iff

theorem residue {n r s : Nat} (h : r % 3 = s % 3) : mod3 n r = mod3 n s := by
  funext x
  simp only [mod3, h]

#print axioms residue

theorem first_extend {n : Nat} (x : Bits n) : first n (extend x) = x := by
  funext i
  simp [first, extend]

#print axioms first_extend

theorem extend_first (n : Nat) (x : Nat → Bool) (i : Nat) :
    extend (first n x) i = if i < n then x i else false := by
  by_cases h : i < n <;> simp [extend, first, h]

#print axioms extend_first

theorem weight_first (n : Nat) (x : Nat → Bool) :
    weight (first n x) = popcountBelow n x := by
  unfold weight first popcountBelow
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i h k
      simp
  rw [← e, List.countP_map]
  rfl

#print axioms weight_first

theorem mod3_first (n r : Nat) (x : Nat → Bool) :
    mod3 n r (first n x) = MOD 3 r n x := by
  simp only [mod3, weight_first, MOD]

#print axioms mod3_first

theorem mod3_extend {n : Nat} (r : Nat) (x : Bits n) :
    MOD 3 r n (extend x) = mod3 n r x := by
  rw [← mod3_first, first_extend]

#print axioms mod3_extend

end KnuthConjecture
