import KnuthConjecture.Network.TriCount

set_option autoImplicit false

/-! # Both members of a pair enter the same gate -/

namespace KnuthNet.Restriction.Three

open KnuthMatrix KnuthChart TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {a b c : Group} {k : Int} {g : Box}

namespace Pattern

variable (h : Pattern D s v U G o a b c k)
include h

theorem compare_all (ha : a.paired = true) (hb : b.paired = true)
    (hg : g ∈ G) (hx : g.conj = false) : h.comparisons g = true := by
  by_cases on : h.comparisons g = true
  · exact on
  have off (q) : rest q h.comparisons g = true := by simp [rest,avoids,hx,on]
  have first := h.last.swap
  by_cases hc : c.paired = true
  · have ra := h.forced ha hb h.only h.compare hg (off _) (fun _ _ =>
      h.not_used (by simp [marked,Group.rest,ha]))
    have rb := h.swap.forced hb ha h.only h.compare hg (off _) (fun _ _ =>
      h.not_used (by simp [marked,Group.rest,hb]))
    have rc := first.forced hc ha h.only h.compare hg (off _) (fun _ _ =>
      h.not_used (by simp [marked,Group.rest,hc]))
    have nd := (List.nodup_append.mp (h.split.nodup_iff.mp h.nd)).2.1
    have sub : marked a b c ⊆ [g.a,g.b] := by
      simpa [marked,Group.rest,ha,hb,hc,Box.reads] using And.intro ra (And.intro rb rc)
    have := nodup_length_le145 _ _ nd sub
    simp [marked,Group.rest,ha,hb,hc] at this
  have small := first.count ha h.only h.compare
  simp [Group.names,Group.rest,hc] at small
  exact (Bool.false_ne_true ((small g hg).symm.trans (off c))).elim

theorem right_and (ha : a.paired = true) (hb : b.paired = true)
    (hg : g ∈ G) (r : g.reads a.right) : g.conj = true := by
  cases t : g.conj with
  | false =>
    have off := h.not_used (g := g) (i := a.right) (by simp [marked,Group.rest,ha]) r
    exact (Bool.false_ne_true (off.symm.trans (h.compare_all ha hb hg t))).elim
  | true => rfl

theorem meet (ha : a.paired = true) (hb : b.paired = true) :
    Siblings G o a.left a.right := by
  have l : a.left ∈ marked a.flip b c := by simp [marked,Group.rest,Group.flip,ha]
  obtain ⟨g,hg,r⟩ := (h.flip ha).reader l
  have conj := (h.flip ha).right_and ha hb hg r
  have m : a.left ∈ a.names := List.mem_cons_self
  have t := h.forced ha hb h.only h.compare hg
    (rest_of r m (by simp [comparisons,Agreement.crossing,conj]))
    (fun _ _ => h.not_used (by simp [marked,Group.rest,ha]))
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (h.perm.nodup_iff.mp h.nd)).1).1
  have ne : a.left ≠ a.right := by simpa [Group.names,Group.rest,ha] using nd
  exact ⟨h.left_once ha,h.right_once ha,g,hg,(Box.inputs r t ne).imp
    (fun z => ⟨z.1.symm,z.2.symm⟩) (fun z => ⟨z.2.symm,z.1.symm⟩)⟩

#print axioms meet

end Pattern

end KnuthNet.Restriction.Three
