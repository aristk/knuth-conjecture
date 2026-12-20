import KnuthConjecture.Network.SignTable

set_option autoImplicit false

/-! # Five reads and two remaining products

Order the five independent signs in four groups according to whether
they occur in both products, only the first, only the second or neither.
Only the lengths of the first three groups are needed.
-/

namespace KnuthNet.Seven

open TableSearch

def five := [0,1,2,3,4].map column

def signs (k d r : Nat) (p q : Bool) : List Nat :=
  let u := neg p (codeXor (five.take (k+d)))
  let v := neg q (codeXor (five.take k ++ (five.drop (k+d)).take r))
  u :: v :: five

def search (k d r : Nat) (p q c : Bool) : Bool :=
  possible (goal c (signs k d r p q)) 5 five

def accepting (L : List Nat) (c : Bool) : List Nat :=
  (List.range 32).filter (indicator c L).testBit

set_option Elab.async false
set_option maxHeartbeats 9000000 in
theorem checked (k d r : Nat) (p q c : Bool) (hu : 2 ≤ k + d)
    (hv : 2 ≤ k + r) (ht : k + d + r ≤ 5) : search k d r p q c = true →
    k = 0 ∧ d = 2 ∧ r = 2 ∧ (if c then p = false ∧ q = false else p ≠ q) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl <;> try omega
  all_goals cases c <;> cases p <;> cases q <;> decide +kernel

theorem few (p q c : Bool) :
    (if c then p = false ∧ q = false else p ≠ q) →
    (accepting (signs 0 2 2 p q) c).length ≤ 10 := by
  cases c <;> cases p <;> cases q <;> decide +kernel

theorem rows (w : List Bool) (hw : w.length = 5) :
    ∃ i ∈ List.range 32, five.map (fun x => x.testBit i) = w := by
  have he : (allMasks 5).all (fun u =>
      (List.range 32).any fun i => five.map (fun x => x.testBit i) == u) = true := by
    decide +kernel
  obtain ⟨i, hi, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp he w (mem_allMasks_iff145.mpr hw))
  exact ⟨i, hi, beq_iff_eq.mp h⟩

#print axioms checked
#print axioms few
#print axioms rows

end KnuthNet.Seven
