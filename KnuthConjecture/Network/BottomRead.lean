import KnuthConjecture.Network.CornerChange

set_option autoImplicit false

/-! # The possible reads of the planar branch -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix

variable {E : Cost} {a b d t : Signal} {p c : Bool} {u v w : Bool → Bool}

theorem axis_points (m : a ∈ [same X,same Y]) :
    a.1 = a.2 ∧ a.1 (false,false,false) = false ∧ a.1 (true,true,false) = true ∧
      ∀ i, ∃ j, a.1 (j,!j,false) = i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨rfl,rfl,rfl,fun i => ⟨i,rfl⟩⟩
  exact ⟨rfl,rfl,rfl,fun i => ⟨!i,Bool.not_not _⟩⟩

theorem axis_cost (m : a ∈ [same X,same Y]) :
    ¬EqualCuts a.1 bottom ∧ ¬EqualCuts a.1 (middle false) ∧
      ¬EqualCuts bottom (middle false) := by
  obtain ⟨_,x,_,e⟩ := axis_points m
  obtain ⟨j,hj⟩ := e true
  obtain ⟨i,hi⟩ := e false
  have b (j) : bottom (j,!j,false) = false := by simp [bottom,X,Y]
  exact ⟨fun h => Bool.false_ne_true (x.symm.trans (((h _ _).mpr
    (show bottom (false,false,false) = bottom (j,!j,false) from (b j).symm)).trans hj)),
    fun h => Bool.false_ne_true (((h _ _).mp (x.trans hi.symm)).trans (cross.off _ i)),
    fun h => Bool.false_ne_true ((h (false,false,false) (false,true,false)).mp rfl)⟩

theorem axis_op (m : a ∈ [same X,same Y]) (sh : Shape c t b d)
    (k : Gate E a t b) : c = false ∧
    ∃ r s, May E a.1 r ∧ May E t.1 s ∧
      ∀ x, b.2 x = (r (a.1 x) && !s (t.2 x)) := by
  obtain ⟨eq,x,y,e⟩ := axis_points m
  obtain ⟨q,hq,op⟩ := k.normal
  rw [sh.first,sh.left] at hq
  have off (i) : q i true = false := by
    obtain ⟨j,hj⟩ := e i
    have h := hq (j,!j,false)
    rw [hj,show middle c (j,!j,false) = true from cross.off _ _] at h
    simpa [bottom,X,Y] using h.symm
  have top : q true c = true := by
    have h := hq (true,true,false)
    rw [y,show middle c (true,true,false) = c by cases c <;> rfl] at h
    exact h.symm
  have zero : q false false = false := by
    have h := hq (false,false,false)
    rw [x,show middle c (false,false,false) = false from cross.zero _] at h
    exact h.symm
  have cv : c = false := by
    cases hv : c
    · rfl
    rw [hv,off] at top
    contradiction
  rw [cv] at top
  have val (i j) : q i j = (i && !j) := by
    cases j
    · cases i;exact zero;exact top
    simpa using off i
  obtain ⟨r,s,hr,hs,rs⟩ := op ⟨⟨false,by rw [zero,top];decide⟩,
    ⟨true,by rw [top,off];decide⟩⟩
  exact ⟨cv,r,s,hr,hs,fun i => by rw [rs,val,eq]⟩

theorem no_double (sh : Shape c t b d) (k : Gate E a a b) (m : a ∈ plane t) : False := by
  obtain ⟨q,eq⟩ := k.base
  rw [sh.left] at eq
  have step (i j) (e : a.1 (i,j,false) = a.1 (true,true,false)) : (i && j) = true := by
    change bottom (i,j,false) = bottom (true,true,false)
    rw [eq,e,← eq]
  rcases List.mem_cons.mp m with rfl|u
  · rw [sh.first] at step
    cases c
    · exact Bool.false_ne_true (step false false rfl)
    exact Bool.false_ne_true (step false true rfl)
  obtain ⟨_,_,p,e⟩ := axis_points u
  obtain ⟨i,hi⟩ := e true
  have v := step i (!i) (hi.trans p.symm)
  simp at v

theorem bottom_read (g : ForkOr E p t b d) (sh : Shape c t b d) :
    Gate E (same X) (same Y) b ∨
      ∃ a ∈ [same X,same Y], Gate E a t b := by
  rcases From.or_read g.left with ⟨x,u,y,v,w⟩|⟨z,m,w⟩
  · have ne : x ≠ y := by
      intro e
      subst y
      exact no_double sh w (List.mem_cons_of_mem _ u)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl
    · contradiction
    · exact .inl w
    · exact .inl w.swap
    contradiction
  rcases List.mem_cons.mp m with rfl|m
  · exact (no_double sh w List.mem_cons_self).elim
  exact .inr ⟨_,m,w.swap⟩

end KnuthNet.Restriction.Edit
