import KnuthConjecture.Network.SevenTable
import KnuthConjecture.Network.ChoiceTable
import KnuthConjecture.Network.SearchSplit

set_option autoImplicit false

/-! # Five independent signs with a parity supplied at the input

On fixing one of the triangle ports, the remaining port carries a
parity of three or five signs. With only four ordinary inputs the
missing sign has to be in this parity. -/

namespace KnuthNet.TableSearch

def subChoices (k : List Nat → Bool) : List Nat → Bool
  | [] => k []
  | x :: L => subChoices (fun R => k (x :: R)) L || subChoices k L

theorem subChoices.sound {k : List Nat → Bool} {U L : List Nat}
    (hu : U.Sublist L) (he : k U = true) : subChoices k L = true := by
  induction hu generalizing k with
  | slnil => exact he
  | cons _ _ ih => rw [subChoices,Bool.or_eq_true]; exact .inr (ih he)
  | cons_cons x _ ih =>
    rw [subChoices,Bool.or_eq_true]
    exact .inl (ih (k := fun R => k (x :: R)) he)

end KnuthNet.TableSearch

namespace KnuthNet.Heavy

open TableSearch

def extra (d : Nat) := codeXor (Seven.five.take d)
def target5 := goal true Seven.five
def short (d : Nat) := extra d :: Seven.five.tail
def full (d : Nat) := extra d :: Seven.five

set_option maxHeartbeats 150000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem large (d : Nat) (hd : d = 3 ∨ d = 5) :
    subChoices (allows target5 6) (full d) = false := by
  change subChoices (allows target5 6)
    [extra d, column 0, column 1, column 2, column 3, column 4] = false
  simp only [subChoices,Bool.or_eq_false_iff]
  rcases hd with rfl | rfl
  all_goals repeat' apply And.intro
  all_goals decide +kernel

theorem smaller (d : Nat) (hd : d = 3 ∨ d = 5) :
    subChoices (fun L => decide (L.length < 5) && allows target5 7 L) (short d) = false := by
  rcases hd with rfl | rfl <;> decide +kernel

theorem small (d : Nat) (hd : d = 3 ∨ d = 5) : possible target5 7 (short d) = false := by
  change pairs (step target5 3 (possible target5 6)) []
    [extra d, column 1, column 2, column 3, column 4] = false
  simp only [pairs,right,List.nil_append,List.cons_append,Bool.or_eq_false_iff, and_true]
  rcases hd with rfl | rfl
  all_goals repeat' apply And.intro
  all_goals apply stepThree (h := rfl)
  all_goals first | unfold tryGate | skip
  all_goals apply splitGate
  all_goals decide +kernel

#print axioms large
#print axioms small

end KnuthNet.Heavy
