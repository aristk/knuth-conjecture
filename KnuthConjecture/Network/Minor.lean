import KnuthConjecture.Network.Incidence
import KnuthConjecture.Network.Square

set_option autoImplicit false

/-!
# Elimination of a block of equations

For the guess and phase correction argument only the complementary
minor has to be invertible. This permits successive single pivots,
without using the determinant expansion.
-/

namespace KnuthMatrix

variable {Y : List Nat} {R I J : Rows} {r : Row} {q : Nat}

theorem Square.impulse (h : Square Y (r :: R)) :
    ∃ z : Bits, Supported Y z ∧ parityOver r z = true ∧
      ∀ a ∈ R, parityOver a z = false := by
  obtain ⟨z, hs, he⟩ := h.solve (fun a => decide (a = r))
  refine ⟨z, hs, by simpa using he r List.mem_cons_self, ?_⟩
  intro a ha
  have hn : a ≠ r := fun e => (List.nodup_cons.mp h.rows).1 (e ▸ ha)
  exact (he a (List.mem_cons_of_mem _ ha)).trans (decide_eq_false hn)

#print axioms Square.impulse

theorem Square.pick (h : Square Y (r :: R)) :
    ∃ q ∈ Y, q ∈ r ∧ Square (Y.erase q) R := by
  obtain ⟨z, hs, ho, he⟩ := h.impulse
  apply Classical.byContradiction
  intro hn
  have hz : parityOver r z = false := by
    apply par_zero
    intro q hq
    cases eq : z q with
    | false => rfl
    | true =>
      have hy : q ∈ Y := Classical.byContradiction fun e => by
        have := hs q e
        rw [eq] at this
        contradiction
      exact False.elim (hn ⟨q, hy, hq, h.pivot hy hs he eq⟩)
  rw [ho] at hz
  contradiction

#print axioms Square.pick

def Minor (Y : List Nat) (I J : Rows) (X Z : List Nat) : Prop :=
  Y.Perm (X ++ Z) ∧ X.length = I.length ∧
  (∀ i ∈ X, i ∈ I.flatten) ∧ Square Z J

theorem Minor.cons {X Z : List Nat} (h : Minor (Y.erase q) I J X Z)
    (hq : q ∈ Y) (hm : q ∈ (r :: I).flatten) :
    Minor Y (r :: I) J (q :: X) Z := by
  refine ⟨(List.perm_cons_erase hq).trans (h.1.cons q),
    congrArg Nat.succ h.2.1, ?_, h.2.2.2⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact hm
  rw [List.flatten_cons]
  exact List.mem_append_right _ (h.2.2.1 i hi)

#print axioms Minor.cons

theorem Square.minor (h : Square Y (I ++ J)) :
    ∃ X Z : List Nat, Minor Y I J X Z := by
  induction I generalizing Y with
  | nil => exact ⟨[], Y, .refl _, rfl, by simp, h⟩
  | cons r I ih =>
    obtain ⟨q, hq, hr, hp⟩ := Square.pick (R := I ++ J) h
    obtain ⟨X, Z, hm⟩ := ih hp
    exact ⟨q :: X, Z, hm.cons hq (by rw [List.flatten_cons]; exact List.mem_append_left _ hr)⟩

#print axioms Square.minor

theorem Isolates.minor (hi : Isolates Y I q) (h : Square Y (I ++ J)) (hq : q ∈ Y) :
    ∃ X Z : List Nat, Minor Y I J X Z ∧ q ∈ X := by
  have hm := hi.mem hq
  cases I with
  | nil => simp at hm
  | cons r I =>
    obtain ⟨X, Z, hs⟩ := (hi.pivot h hq).minor
    exact ⟨q :: X, Z, hs.cons hq hm, List.mem_cons_self⟩

#print axioms Isolates.minor

end KnuthMatrix
