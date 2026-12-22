import KnuthConjecture.Network.DualCut

set_option autoImplicit false

/-! # Normal form at an OR output -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix KnuthChart

variable {E : Cost} {a b d t : Signal} {p : Bool}

structure ForkOr (E : Cost) (p : Bool) (t b d : Signal) : Prop where
  first : Gate E (same X) (same Y) t
  left : From E (plane t) b
  right : Gate E (same Z) t d
  zero : t.1 (false,false,false) = false
  low : ∀ x, maj x = (b.1 x || d.1 x)
  high : ∃ u v s, May E b.1 u ∧ May E d.1 v ∧ May E maj s ∧
    ∀ x, goal p x = s (u (b.2 x) || v (d.2 x))

theorem fork_normal (h : Gate E (same X) (same Y) t) (l : From E (plane t) b)
    (k : Gate E (same Z) t d) (w : Root E b d threshold) :
    ∃ E' : Cost, E'.length = E.length ∧ ∃ p t b d, ForkOr E' p t b d := by
  obtain ⟨i,j,z,u,v,s,lo,hu,hv,hs,hi⟩ := corner_root h l k w
  let m := invert (!z)
  let a := t.1 (m (false,false,false))
  have first : Gate (reprice m E) (same X) (same Y) (rotate (!z) a t) := by
    rw [← rotate_basic (!z) (x := X) (by simp [trio]),← rotate_basic (!z) (x := Y) (by simp [trio])]
    exact (h.reindexing m).turn_all (!z) (!z) a
  have right : Gate (reprice m E) (same Z) (rotate (!z) a t) (rotate (!z) (!j) d) := by
    rw [← rotate_basic (!z) (x := Z) (by simp [trio])]
    exact (k.reindexing m).turn_all (!z) a (!j)
  refine ⟨reprice m E,List.length_map _,!z,_,_,_,first,l.twist (!z) a (!i),right,?_,?_,?_⟩
  · exact Bool.xor_self _
  · intro x
    have e : xor (!z) (maj (m x)) = maj x := congrFun (maj.selfdual (!z)) x
    rw [← e,lo,as_or]
    rfl
  have s' := hs.adjusted m (!z)
  rw [show xor (!z) ∘ maj ∘ m = maj from maj.selfdual _] at s'
  refine ⟨_,_,_,hu.adjusted m (!i),hv.adjusted m (!j),s',fun x => ?_⟩
  change xor (!z) (disj (m x)) = xor (!z) (s (xor (!z)
    (adjust (!i) u (xor (!i) (b.2 (m x))) || adjust (!j) v (xor (!j) (d.2 (m x))))))
  simp only [adjust,hi,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  rw [← as_or i j z]
  simp

theorem parallel_normal (h : Parallel E) :
    ∃ E' : Cost, E'.length = E.length ∧ ∃ p t b d, ForkOr E' p t b d := by
  obtain ⟨_,len,_,_,_,f,g,k,w⟩ := framed h
  rcases at_most_one f g k w with t|t
  · obtain ⟨_,e,q⟩ := fork_normal f t (single_z f t k w) w
    exact ⟨_,e.trans len,q⟩
  obtain ⟨_,e,q⟩ := fork_normal f t (single_z f t g w.swap) w.swap
  exact ⟨_,e.trans len,q⟩

end KnuthNet.Restriction.Edit
