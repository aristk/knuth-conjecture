import KnuthConjecture.Network.OrFaces

set_option autoImplicit false

/-! # A change off the last input path -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix

variable {E : Cost} {a b d t : Signal} {p c : Bool} {u : Bool → Bool} {x : TB}

def FreePlane (E : Cost) : Prop := ∀ f, Planar f → ¬Paid E f

theorem FreePlane.fixed (h : FreePlane E) (g : May E x u) (k : Planar x) :
    u = id := g.resolve_right (h _ k)

private theorem Tap.still (h : FreePlane E) (t : Tap E a b) (p : Planar a.1)
    (e : a.1 = a.2) : b.1 = b.2 := by
  obtain ⟨_,_,u,v,w⟩ := t
  rw [u,v,e,w.resolve_right (h _ p)]

theorem FreePlane.still (h : FreePlane E) (g : ForkOr E p t b d) :
    t.1 = t.2 ∧ b.1 = b.2 := by
  obtain ⟨u,v,q,i,j,e,k⟩ := g.first
  have f : t.1 = t.2 := by
    rw [e,k,i.still h (by intro i j k;rfl) rfl,j.still h (by intro i j k;rfl) rfl]
  have keep (a : Signal) (m : a ∈ plane t) : Planar a.1 ∧ a.1 = a.2 := by
    simp only [plane,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨g.first.planar.1,f⟩
    all_goals exact ⟨fun _ _ _ => rfl,rfl⟩
  obtain ⟨a,ma,w,mw,x,y,l,kx,ky,e',k'⟩ := g.left
  exact ⟨f,by rw [e',k',kx.still h (keep a ma).1 (keep a ma).2,
    ky.still h (keep w mw).1 (keep w mw).2]⟩

private theorem need_plane (g : ForkOr E p t b d) (sh : Shape c t b d) :
    ∃ f, Planar f ∧ Paid E f := by
  apply Classical.byContradiction
  intro neg
  have h : FreePlane E := fun f u k => neg ⟨f,u,k⟩
  obtain ⟨x,y⟩ := h.still g
  obtain ⟨u,v,s,m,_,_,e⟩ := g.high
  obtain ⟨w,r,_,o,k⟩ := g.right_high sh
  have bu := h.fixed m (From.planar g.first g.left).1
  have tr := h.fixed o g.first.planar.1
  have val (i) := (goal.pivot p i).symm.trans (e (p,p,i))
  have eq (i) : i = s (bottom (p,p,i) || v (w i && cross c p p)) := by
    have q := val i
    rw [bu,← y,sh.left,k,tr,← x,sh.first] at q
    exact q
  have a := eq false
  have z := eq true
  cases p <;> simp [bottom,X,Y,cross.zero] at a z <;> exact Bool.false_ne_true (a.symm.trans z)

theorem Planar.away (h : Planar x) (c : Bool) :
    ¬EqualCuts x Z ∧ ¬EqualCuts x (side c) ∧ ¬EqualCuts x maj := by
  have s (y : TB) (k : y (false,true,true) ≠ y (false,true,false)) : ¬EqualCuts x y :=
    fun e => k ((e _ _).mp (h false true true))
  refine ⟨s _ (by decide),s _ ?_,s _ (by decide)⟩
  simp [side,middle,X,Y,Z,cross]

theorem path_fixed (g : ForkOr E p t b d) (sh : Shape c t b d) (len : E.length ≤ 2)
    {s u v : Bool → Bool} (hs : May E maj s) (hv : May E d.1 v) (hu : May E Z u)
    (inv : ∀ j, s (v (u j)) = j) : s = id ∧ v = id ∧ u = id := by
  obtain ⟨f,pl,paid⟩ := need_plane g sh
  obtain ⟨fz,fd,fm⟩ := pl.away c
  rw [sh.right] at hv
  have zd : ¬EqualCuts Z (side c) := by
    intro e
    have v := (e (false,false,false) (false,false,true)).mpr
    exact Bool.false_ne_true (v (by simp [side,middle,X,Y,Z,cross.zero]))
  have zm : ¬EqualCuts Z maj :=
    fun e => Bool.false_ne_true ((e (false,false,false) (false,false,true)).mpr rfl)
  have dm : ¬EqualCuts (side c) maj :=
    fun e => Bool.false_ne_true ((e (false,false,false) (true,true,false)).mp rfl)
  rcases hu with rfl|zu
  · rcases hv with rfl|dv
    · exact ⟨funext inv,rfl,rfl⟩
    have a := hs.resolve_right (fun k => paid.at_most_two dv k len fd fm dm)
    subst s
    exact ⟨rfl,funext inv,rfl⟩
  have a := hs.resolve_right (fun k => paid.at_most_two zu k len fz fm zm)
  have b := hv.resolve_right (fun k => paid.at_most_two zu k len fz fd zd)
  subst s v
  exact ⟨rfl,rfl,funext inv⟩

theorem ForkOr.fixed (g : ForkOr E p t b d) (sh : Shape c t b d) (len : E.length ≤ 2) :
    ∃ u v, May E b.1 u ∧ May E t.1 v ∧
      ∀ i j k, goal p (i,j,k) = (u (b.2 (i,j,k)) || (k && v (t.2 (i,j,k)))) := by
  obtain ⟨u,x,s,mu,mx,ms,out⟩ := g.high
  obtain ⟨z,v,mz,mv,w⟩ := g.right_high sh
  have B := (From.planar g.first g.left).2
  have T := g.first.planar.2
  have val (k) : k = s (u (b.2 (p,p,false)) || x (z k && v (t.2 (p,p,false)))) := by
    rw [← B p p k,← T p p k,← w,← out,goal.pivot]
  have inv : ∀ k, s (x (z k)) = k := by
    have d : u (b.2 (p,p,false)) = false := by
      cases h : u (b.2 (p,p,false))
      · rfl
      have e := val false
      have f := val true
      simp [h] at e f
      exact (Bool.false_ne_true (e.symm.trans f)).elim
    have e : v (t.2 (p,p,false)) = true := by
      cases h : v (t.2 (p,p,false))
      · have e := val false
        have f := val true
        simp [h] at e f
        exact (Bool.false_ne_true (e.symm.trans f)).elim
      rfl
    intro k
    simpa [d,e] using (val k).symm
  obtain ⟨rfl,rfl,rfl⟩ := path_fixed g sh len ms mx mz inv
  exact ⟨u,v,mu,mv,by intro i j k;rw [out,w];rfl⟩

end KnuthNet.Restriction.Edit
