import KnuthConjecture.Network.Net

set_option autoImplicit false

namespace KnuthNet

open KnuthMatrix

variable {X Y P : List Nat} {R : Rows} {a b : Row} {p u q : Nat} {D : Domain} {v : Values}

def extend (v : Values) (q : Nat) (s : Sig) : Values :=
  fun x i => if i = q then s x else v x i

theorem Lin.factor (h : Lin X Y ((p :: u :: a) :: (p :: u :: b) :: R) P)
    (hq : q ∉ X ++ Y) :
    Lin X (q :: Y) ([q, p, u] :: (q :: a) :: (q :: b) :: R) P := by
  have pe : (X ++ q :: Y).Perm (q :: (X ++ Y)) := List.perm_middle
  have hy : q ∉ Y := fun hm => hq (List.mem_append_right _ hm)
  refine ⟨pe.nodup_iff.mpr (List.nodup_cons.mpr ⟨hq, h.names⟩), ?_, ?_,
    h.square.factor hy (fun hm => hq (h.rows q hm))⟩
  · intro i hm
    apply pe.mem_iff.mpr
    by_cases hi : i = q
    · rw [hi]; exact List.mem_cons_self
    apply List.mem_cons_of_mem
    apply h.rows
    simp [hi] at hm ⊢
    grind only
  · exact fun i hi => pe.mem_iff.mpr (List.mem_cons_of_mem _ (h.ports i hi))

#print axioms Lin.factor

/-- Give the new wire the XOR of the shared pair. All old equations still
    hold on the extended assignment, and replacing that pair preserves parity. -/
theorem Holds.factor (h : Holds D v ((p :: u :: a) :: (p :: u :: b) :: R))
    (hq : q ∉ ((p :: u :: a) :: (p :: u :: b) :: R).flatten) :
    Holds D (extend v q (fun x => xor (v x p) (v x u)))
      ([q, p, u] :: (q :: a) :: (q :: b) :: R) := by
  let w := extend v q (fun x => xor (v x p) (v x u))
  have old : Holds D w ((p :: u :: a) :: (p :: u :: b) :: R) := by
    apply h.congr
    intro i hi
    have hn : i ≠ q := fun e => hq (e ▸ hi)
    exact Same.of_eq (fun x _ => by simp [wire, w, extend, hn])
  have eq (x : Bits) : w x q = xor (w x p) (w x u) := by
    have hp : p ≠ q := fun e => hq (by rw [← e]; simp)
    have hu : u ≠ q := fun e => hq (by rw [← e]; simp)
    simp [w, extend, hp, hu]
  have pair (r : Row) : par w (q :: r) = par w (p :: u :: r) := by
    funext x
    change xor (w x q) (parityOver r (w x)) = xor (w x p) (xor (w x u) (parityOver r (w x)))
    rw [eq, Bool.xor_assoc]
  change Holds D w _
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨false, fun x _ => ?_⟩
    change xor (w x q) (xor (w x p) (xor (w x u) false)) = false
    rw [eq, Bool.xor_false, Bool.xor_self]
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [pair]
    exact old _ List.mem_cons_self
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [pair]
    exact old _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact old r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

#print axioms Holds.factor

end KnuthNet
