import KnuthConjecture.Network.OrdinaryTrim

set_option autoImplicit false

/-! # Constraints between two accepting inputs

Give each wire that changes a bit specifying which endpoint it follows.
An XOR with two changing inputs stays fixed when the bits agree.
For an AND staying fixed, one implication suffices. If its output
changes as well, the new bit is the minimum or maximum of the two.
A wire occurring once either can be solved for or can be changed
at one of the two constant assignments. -/

namespace KnuthNet.Agreement

open KnuthMatrix

inductive Rule
  | copy (a b : Nat)
  | imp (a b : Nat)
  | meet (a b c : Nat) (p : Bool)
  deriving DecidableEq

def merge (p a b : Bool) : Bool := xor p (xor p a && xor p b)

def Rule.ok (z : Bits) : Rule → Prop
  | .copy i j => z i = z j
  | .imp i j => z i = false ∨ z j = true
  | .meet i j k p => z k = merge p (z i) (z j)

def names : Rule → List Nat
  | .copy i j | .imp i j => [i,j]
  | .meet i j k _ => [i,j,k]

def one : Rule → Bool
  | .copy _ _ => true
  | _ => false

def Holds (C : List Rule) (z : Bits) : Prop := ∀ r ∈ C, Rule.ok z r

def Rigid (C : List Rule) (U : List Nat) : Prop :=
  ∀ z, Holds C z → ∀ i ∈ U, ∀ j ∈ U, z i = z j

variable {i j : Nat} {U : List Nat} {C : List Rule} {r : Rule} {x y : Bits}

theorem constant (C : List Rule) (b : Bool) : Holds C (fun _ => b) := by
  intro t _
  cases t with
  | copy => rfl
  | imp => cases b <;> simp [Rule.ok]
  | meet _ _ _ p => cases b <;> cases p <;> rfl

theorem Rule.transfer (h : Rule.ok x r) (e : ∀ i ∈ names r, y i = x i) : Rule.ok y r := by
  cases r <;> simp [names] at e <;> simp [ok,e.1] at * <;> simp_all

def set (x : Bits) (i : Nat) (b : Bool) : Bits := fun j => if j = i then b else x j

theorem Holds.set (h : Holds C x) (hi : i ∉ C.flatMap names) (b : Bool) :
    Holds C (set x i b) := by
  intro r hr
  apply Rule.transfer (h _ hr)
  intro j hj
  have ne : j ≠ i := fun e => hi (List.mem_flatMap.mpr ⟨r,hr,e ▸ hj⟩)
  simp [Agreement.set,ne]

def Block (r : Rule) (i : Nat) : Prop :=
  ∃ b, Rule.ok (set (fun _ => b) i (!b)) r

def Solve (r : Rule) (i : Nat) : Prop :=
  ∀ z, ∃ b, Rule.ok (set z i b) r

theorem leaf (h : (names r).count i = 1) :
    Block r i ∨ (Solve r i ∧ 2 ≤ (names r).length ∧
      ((names r).length = 2 → one r = true)) := by
  have m := List.count_pos_iff.mp (by omega : 0 < (names r).count i)
  cases r with
  | copy a b =>
    refine .inr ⟨?_,by simp [names],fun _ => rfl⟩
    intro z
    simp [names] at m
    rcases m with rfl|rfl
    · exact ⟨z b,by simp [Rule.ok,set]⟩
    exact ⟨z a,by simp [Rule.ok,set]⟩
  | imp a b =>
    left
    simp [names] at m
    rcases m with rfl|rfl
    · exact ⟨true,Or.inl (by simp [set])⟩
    exact ⟨false,Or.inr (by simp [set])⟩
  | meet a b c p =>
    simp [names] at m
    rcases m with rfl|rfl|rfl
    · have nb : b ≠ i := by rintro rfl; simp [names,List.count_cons] at h <;> omega
      have nc : c ≠ i := by rintro rfl; simp [names,List.count_cons] at h <;> omega
      exact .inl ⟨p,by simp [Rule.ok,set,nb,nc,merge]⟩
    · have na : a ≠ i := by rintro rfl; simp [names,List.count_cons] at h <;> omega
      have nc : c ≠ i := by rintro rfl; simp [names,List.count_cons] at h <;> omega
      exact .inl ⟨p,by simp [Rule.ok,set,na,nc,merge]⟩
    have na : a ≠ i := by rintro rfl; simp [names,List.count_cons] at h <;> omega
    have nb : b ≠ i := by rintro rfl; simp [names,List.count_cons] at h <;> omega
    exact .inr ⟨fun z => ⟨merge p (z a) (z b),by simp [Rule.ok,set,na,nb]⟩,
      by simp [names],by simp [names]⟩

end KnuthNet.Agreement
