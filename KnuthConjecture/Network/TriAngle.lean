import KnuthConjecture.Network.TriPrice
import KnuthConjecture.Network.CornerCount

set_option autoImplicit false

/-! # Two XOR gates compare the three surviving inputs -/

namespace KnuthNet.Restriction.Three

open KnuthMatrix KnuthChart TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {a b c : Group} {k : Int} {g : Box}

open Agreement

theorem answer.eq (bal : k % 3 = 0) (x y z : Bool) :
    answer k x y z = agree3 x y z := by
  simpa [Block.test,unbalanced,turn,bal] using normalized k x y z

def corner (p : Bool) : Trio := (p,p,p)

namespace Pattern

variable (h : Pattern D s v U G o a b c k)
include h

def point (p : Bool) : Bits := h.row (face a b c (corner p))

def comparisons := crossing (h.point false) (h.point true) v

theorem still (hi : i ∈ marked a b c) :
    moves (h.point false) (h.point true) v i = false := by
  obtain ⟨p,hp⟩ := h.edge_const hi
  simp [moves,point,hp]

theorem compare :
    2 ≤ (G.filter h.comparisons).length := by
  have bal := h.tight.1
  obtain ⟨f,ef,rf⟩ := h.edge_read
  have eq (t) : s (h.row (face a b c t)) = agree3 (X t) (Y t) (Z t) := by
    rw [h.edge_value,answer.eq bal]
  have mov (i) (hi : i ∈ kept a b c) : moves (h.point false) (h.point true) v i = true := by
    obtain ⟨p,hp⟩ := rf i hi
    have m : f i ∈ trio := ef ▸ List.mem_map_of_mem hi
    simp [trio] at m
    unfold moves point
    rw [hp,hp,xor_exchange,Bool.xor_self,Bool.false_xor]
    rcases m with e|e|e <;> rw [e] <;> rfl
  refine three_moving h.toActive (Nat.le_succ_of_le h.size) (h.valid _) (h.valid _)
    (by unfold point; rw [eq,eq]; rfl) ?_ ?_
  · let p := moves (h.point false) (h.point true) v
    change (U.filter p).length = 3
    rw [(h.split.filter p).length_eq,List.filter_append,
      List.filter_eq_self.mpr mov,List.filter_eq_nil_iff.mpr (fun i hi => by
        change ¬moves _ _ _ i = true
        rw [h.still hi]; decide)]
    rfl
  intro z
  let t : Trio := (z a.left,z b.left,z c.left)
  refine ⟨h.row (face a b c t),h.valid _,?_,?_⟩
  · intro j hj
    rcases List.mem_append.mp (h.split.subset hj) with l|l
    · obtain ⟨p,hp⟩ := rf _ l
      have m (i) (hi : i ∈ kept a b c) :
          f i t = z i ∧ ∀ x, f i (corner x) = x := by
        simp [kept,trio] at ef
        simp [kept] at hi
        rcases hi with rfl|rfl|rfl <;> simp [ef.1,ef.2.1,ef.2.2,t,corner,X,Y,Z]
      obtain ⟨e,w⟩ := m j l
      change Follow (h.point false) (h.point true) v z _ j
      cases d : z j <;> simp [Follow,side,point,d,hp,e,w]
    obtain ⟨p,hp⟩ := h.edge_const l
    cases d : z j <;> simp [Follow,side,d,point,hp]
  intro e
  unfold point at e
  rw [eq,eq] at e
  change agree3 (X t) (Y t) (Z t) = true at e
  simp [agree3] at e
  have tc : t = corner (Z t) := Prod.ext (e.1.trans e.2) (Prod.ext e.2 rfl)
  rw [tc]
  cases Z t with
  | false => exact .inl rfl
  | true => exact .inr rfl

end Pattern

end KnuthNet.Restriction.Three
