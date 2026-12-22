import KnuthConjecture.Network.OddMiddle

set_option autoImplicit false

/-! # The five-input bound on the odd parity section

One omitted input gives the four-input bound. A four-gate formula
must join a pair. The gate distinguishes 00 from 11, so it singles
out one of them. Fixing its value then exposes majority, equality,
or the partial problem of the preceding lemma.
-/

namespace KnuthNet.Restriction
namespace Odd

theorem three_after_pair : Lower (five 4 true true) [left,A,B,C] 4 := by
  apply Lower.fix (a := left) (R := [A,B,C]) _ .rfl (fun t : Trio => (true,t))
    ⟨false,fun t => by simp [left,pair,corner,W]⟩
  · apply Lower.sample id equal_three .rfl
    refine ⟨true,fun t => ?_⟩
    change test4 true false true (X t) (Y t) (Z t) = xor true (agree3 (X t) (Y t) (Z t))
    rw [positive,Bool.true_xor]
    rfl
  exact needs_control true false false Bool.false_ne_true

theorem private_pair (c : Bool) : Join (five 4 true c) last W [A,B,C] 4 := by
  intro q h det
  have ne : q false false ≠ q true true :=
    distinct_at det (false,true,false,false) (true,true,false,false)
      (by simp [A,B,C,X,Y,Z])
      (by cases c <;> first | exact Bool.false_ne_true | exact Ne.symm Bool.false_ne_true)
  rcases h.diagonal ne with rfl | rfl
  · exact Lower.discard (fun t : Trio => (false,t)) ⟨false,fun t => by simp [pair,corner,W]⟩
      (negative c false (.inl rfl))
  cases c
  · exact one_after_pair
  exact three_after_pair

end Odd

theorem odd_five (c : Bool) : Lower (five 4 true c) (signedFive true) 5 := by
  have sym : Exchangeable (five 4 true c) [Odd.last,W,A,B,C] := five_symm _ _
  have low := odd_four c
  exact by_tree low.changes (by decide)
    (sym.miss (low.weaken (by decide))) (sym.join (Odd.private_pair c))

#print axioms odd_five

end KnuthNet.Restriction
