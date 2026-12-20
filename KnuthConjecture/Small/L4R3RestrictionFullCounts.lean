import KnuthConjecture.Small.L4R3RestrictionCounts

set_option autoImplicit false
namespace L4R3RestrictionFullCounts
open L4R3RestrictionBridge
open L4R3RestrictionCounts

/--
`fixInput` changes only primary-input wires, so it preserves both the
`xorLike` and `andLike` gate counts.  Both follow from the same preserved
length and weighted measure `mu`, via one shared `omega` call. -/
private theorem counts_fixInput
    (i : Nat) (b : Bool) (c : Circuit) :
    Xcount (fixInput i b c) = Xcount c ∧
      Acount (fixInput i b c) = Acount c := by
  have hlen :
      (fixInput i b c).length = c.length :=
    fixInput_length i b c
  have hmu :
      mu (fixInput i b c) = mu c :=
    mu_fixInput i b c
  have hpartsFixed :
      Xcount (fixInput i b c) +
          Acount (fixInput i b c) =
        (fixInput i b c).length :=
    Xcount_Acount_length (fixInput i b c)
  have hpartsOriginal :
      Xcount c + Acount c = c.length :=
    Xcount_Acount_length c
  have hweightedFixed :
      mu (fixInput i b c) =
        3 * Xcount (fixInput i b c) +
          2 * Acount (fixInput i b c) :=
    mu_eq_weighted (fixInput i b c)
  have hweightedOriginal :
      mu c = 3 * Xcount c + 2 * Acount c :=
    mu_eq_weighted c
  constructor <;> omega

/--
`fixInput` changes only primary-input wires, so it preserves the number of
`xorLike` gates.
-/
theorem Xcount_fixInput
    (i : Nat) (b : Bool) (c : Circuit) :
    Xcount (fixInput i b c) = Xcount c :=
  (counts_fixInput i b c).1

/--
`fixInput` changes only primary-input wires, so it preserves the number of
`andLike` gates.
-/
theorem Acount_fixInput
    (i : Nat) (b : Bool) (c : Circuit) :
    Acount (fixInput i b c) = Acount c :=
  (counts_fixInput i b c).2

/--
A four-to-three input restriction preserves the number of `xorLike` gates:
`fixInput` changes wires only, and `dropCircuit4` only relabels the remaining
primary-input wires.
-/
theorem Xcount_restrictCircuit4
    (i : Nat) (b : Bool) (c : Circuit) :
    Xcount (restrictCircuit4 i b c) = Xcount c := by
  unfold restrictCircuit4
  rw [Xcount_dropCircuit4, Xcount_fixInput]

/--
A four-to-three input restriction preserves the number of `andLike` gates.
-/
theorem Acount_restrictCircuit4
    (i : Nat) (b : Bool) (c : Circuit) :
    Acount (restrictCircuit4 i b c) = Acount c := by
  unfold restrictCircuit4
  rw [Acount_dropCircuit4, Acount_fixInput]

end L4R3RestrictionFullCounts
