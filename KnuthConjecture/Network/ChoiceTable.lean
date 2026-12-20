import KnuthConjecture.Network.SignTable

set_option autoImplicit false

/-! # Choosing the external operands from a finite set of columns

A pool may supply the same column more than once. We only need one
order of each multiset, since the program search permits permutations.
-/

namespace KnuthNet.TableSearch

def sums : List Nat → List Nat
  | [] => [0]
  | x :: L => sums L ++ (sums L).map (fun y => x ^^^ y)

def pickOne (f : List Nat → List Nat → Bool) (A : List Nat) : List Nat → Bool
  | [] => false
  | x :: L => f (x :: L) (x :: A) || pickOne f A L

def anyChoice (k : List Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0, _, A => k A
  | d+1, L, A => k A || pickOne (anyChoice k d) A L

def allows (t d : Nat) (L : List Nat) : Bool :=
  Nat.beq (Nat.land (separation L) t) t && possible t d L

variable {x y : Nat} {U L A : List Nat} {k : List Nat → Bool}

theorem sums.zero (L : List Nat) : 0 ∈ sums L := by
  induction L with
  | nil => exact List.mem_cons_self
  | cons _ L ih => exact List.mem_append_left _ ih

theorem sums.add (hx : x ∈ L) (hy : y ∈ sums L) : x ^^^ y ∈ sums L := by
  induction L generalizing y with
  | nil => contradiction
  | cons z L ih =>
    rw [sums] at hy ⊢
    rcases List.mem_cons.mp hx with rfl | hx
    · rcases List.mem_append.mp hy with h | h
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩)
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      simpa [← Nat.xor_assoc] using List.mem_append_left ((sums L).map (fun y => x ^^^ y)) hu
    rcases List.mem_append.mp hy with h | h
    · exact List.mem_append_left _ (ih hx h)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨_, ih hx hu, by rw [← Nat.xor_assoc, Nat.xor_comm z x, Nat.xor_assoc]⟩)

theorem sums.contains (h : x ∈ L) : x ∈ sums L := by simpa using sums.add h (sums.zero L)

theorem sums.code {f : Nat → Nat} (h : ∀ i ∈ U, f i ∈ L) :
    codeXor (U.map f) ∈ sums L := by
  induction U with
  | nil => exact sums.zero _
  | cons i U ih =>
    exact sums.add (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem pickOne.sound {f : List Nat → List Nat → Bool}
    (hu : U ≠ []) (hs : ∀ x ∈ U, x ∈ L)
    (h : ∀ x B M, U.Perm (x :: B) → (∀ y ∈ B, y ∈ M) → f M (x :: A) = true) :
    pickOne f A L = true := by
  induction L with
  | nil =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hu
    exact (List.not_mem_nil (hs x hx)).elim
  | cons x L ih =>
    rw [pickOne, Bool.or_eq_true]
    by_cases hm : x ∈ U
    · exact .inl (h x _ _ (List.perm_cons_erase hm)
        (fun y hy => hs y (List.mem_of_mem_erase hy)))
    exact .inr (ih fun y hy => (List.mem_cons.mp (hs y hy)).resolve_left (fun e => hm (e ▸ hy)))

theorem anyChoice.sound {d : Nat} (hl : U.length ≤ d) (hs : ∀ x ∈ U, x ∈ L)
    (h : ∀ M, M.Perm (U ++ A) → k M = true) : anyChoice k d L A = true := by
  induction d generalizing U L A with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : U.length = 0)] at h
    exact h _ (.refl _)
  | succ d ih =>
    rw [anyChoice, Bool.or_eq_true]
    by_cases hne : U = []
    · subst U; exact .inl (h _ (.refl _))
    apply Or.inr
    apply pickOne.sound hne hs
    intro x B M hu hb
    have := hu.length_eq
    rw [List.length_cons] at this
    apply ih (by omega : B.length ≤ d) hb
    exact fun K he => h K ((he.trans List.perm_middle).trans (hu.append_right _).symm)

#print axioms anyChoice.sound

end KnuthNet.TableSearch
