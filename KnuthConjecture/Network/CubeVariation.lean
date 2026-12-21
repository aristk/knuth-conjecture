import KnuthConjecture.Network.SmallVariation

set_option autoImplicit false

/-! # Complementary rows on five independent signs

We separate the choices for the first three gates to bound the size of
individual kernel reductions. The first operands are the first two
columns, at least one of which has another use.
-/

namespace KnuthNet.TableSearch.Variation

open Seven

private theorem initial {t x y : Nat} {R F : List Nat}
    {k : Bool → List Nat → Bool → List Nat → Bool}
    (a : k true F false (pack 0 (x ^^^ y) :: pack 2 x :: R) = false)
    (b : k true F false (pack 0 (x ^^^ y) :: pack 2 y :: R) = false)
    (c : k true F false (pack 0 (x ^^^ y) :: pack 2 x :: pack 2 y :: R) = false) :
    advance true t 5 true (x::y::F) k (pack 1 x) (pack 1 y) R = false := by
  have ha (z : Nat) : again (pack 1 z) = pack 2 z := by
    simp [again,mark_pack _ (show 1 < 4 by decide),col_pack _ (show 1 < 4 by decide)]
  simp [advance,two,after,check,ha,col_pack _ (show 1 < 4 by decide),
    mark_pack _ (show 1 < 4 by decide),a,b,c,show Nat.beq 2 0 = false from rfl,
    show Nat.beq 1 0 = false from rfl]

private theorem split {t x y d : Nat} {R F : List Nat}
    {k : Bool → List Nat → Bool → List Nat → Bool}
    (a : (fresh x y F && !two x y &&
      check t (k (two x y) (after x y F)) x y (Nat.beq (mark x + mark y) 0)
        false false R) = false)
    (b : (fresh x y F && !Nat.beq (mark x) 2 &&
      check t (k (two x y) (after x y F)) x y (Nat.beq (mark x + mark y) 0)
        true false R) = false)
    (c : (fresh x y F && !Nat.beq (mark y) 2 &&
      check t (k (two x y) (after x y F)) x y (Nat.beq (mark x + mark y) 0)
        false true R) = false)
    (e : (fresh x y F && !Nat.beq (mark x) 2 && !Nat.beq (mark y) 2 &&
      check t (k (two x y) (after x y F)) x y (Nat.beq (mark x + mark y) 0)
        true true R) = false) :
    advance true t (d+1) true F k x y R = false := by
  cases h : fresh x y F
  · simp [advance,h]
  cases hx : Nat.beq (mark x) 2 <;> cases hy : Nat.beq (mark y) 2 <;>
    simp [advance,h,hx,hy] at a b c e ⊢ <;> grind

set_option maxHeartbeats 150000000
set_option maxRecDepth 10000
set_option Elab.async false

def cycle (p d : Nat) : Bool :=
  let t := goal false five
  anyChoice (fun L => Nat.beq (Nat.land (separation L) t) t &&
    scan false t d true [] false (L.map (pack 0))) (d+1) (five.drop p ++ sums (five.take p)) []

theorem four_touched : cycle 4 4 = false := by decide +kernel
theorem three_touched : cycle 3 5 = false := by decide +kernel

set_option exponentiation.threshold 2048 in
theorem critical : scan true (goal false five) 9 true five false (five.map (pack 1)) = false := by
  rw [scan,if_neg (by decide)]
  simp only [five,List.map_cons,List.map_nil,pairs,right,Bool.or_eq_false_iff,
    and_true,List.nil_append,List.cons_append]
  repeat' apply And.intro
  case left.left =>
    apply initial
    all_goals rw [scan,if_neg (by decide)]
    all_goals simp only [pairs,right,Bool.or_eq_false_iff,and_true,List.nil_append,List.cons_append]
    all_goals repeat' apply And.intro
    all_goals apply split
    -- At least one operand of the second gate is a primary. Only XOR is possible.
    all_goals apply Bool.and_eq_false_iff.mpr
    all_goals first | left; decide | right
    all_goals simp only [check,Bool.or_eq_false_iff]
    all_goals refine ⟨?_, Bool.and_eq_false_iff.mpr (.inl (by decide))⟩
    all_goals apply Bool.and_eq_false_iff.mpr
    all_goals first | left; decide | right
    all_goals simp only [Bool.false_eq_true,if_true,if_false]
    all_goals rw [scan,if_neg (by decide)]
    all_goals simp only [pairs,right,Bool.or_eq_false_iff,and_true,List.nil_append,List.cons_append]
    all_goals repeat' apply And.intro
    all_goals decide +kernel
  all_goals decide +kernel

#print axioms three_touched
#print axioms four_touched
#print axioms critical

end KnuthNet.TableSearch.Variation
