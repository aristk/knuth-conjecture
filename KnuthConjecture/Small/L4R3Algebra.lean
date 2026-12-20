import KnuthConjecture.Small.L4Parity

set_option autoImplicit false
namespace L4R3Algebra

/--
Swapping the two operands of an `andLike` gate is equivalent to swapping the
two input-polarity bits.
-/
theorem andLike_swap
    (a b c x y : Bool) :
    evalGate (.andLike a b c) x y =
      evalGate (.andLike b a c) y x := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> rfl

end L4R3Algebra
