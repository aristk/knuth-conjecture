import KnuthConjecture.Network.BottomRead

set_option autoImplicit false

/-! # The second restriction needs at least three changes -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix

variable {E : Cost} {a b d t : Signal} {p c : Bool} {u v w : Bool → Bool}

/-- If the left branch uses one variable and the first XOR, its
    output phase must change. The input variable must change too.
    Now the first XOR cannot be changed at either of its uses, yet
    the two branches require opposite values at the origin. -/
theorem shared_forbidden (g : ForkOr E false t b d) (sh : Shape c t b d)
    (len : E.length ≤ 2) (m : a ∈ [same X,same Y]) (k : Gate E a t b)
    (hu : May E b.1 u) (hv : May E t.1 v)
    (dis : ∀ i j, u (b.2 (i,j,false)) = (i || j))
    (pivot : v (t.2 (false,false,false)) = true) : False := by
  obtain ⟨rfl,r,s,hr,hs,eq⟩ := axis_op m sh k
  obtain ⟨x,y,_,_,e⟩ := g.first_high sh
  obtain ⟨_,at0,_,off⟩ := axis_points m
  have inv : u ≠ id := by
    intro he
    subst u
    have ones (i) : r i = true := by
      obtain ⟨j,hj⟩ := off i
      have v := dis j (!j)
      rw [eq,hj] at v
      exact (Bool.and_eq_true_iff.mp (by simpa only [id_eq,Bool.or_not_self] using v :
        (r i && !s (t.2 (j,!j,false))) = true)).1
    apply sum_not_corner (fun i => x (!i)) (fun j => y (!j)) s
    intro i j
    have v := dis (!i) (!j)
    rw [eq,ones,e] at v
    simpa [cross] using congrArg (!·) v
  have zero := dis false false
  rw [eq,at0] at zero
  have one := dis true true
  have diff : u false ≠ u true :=
    transmits (a := (r false && !s (t.2 (false,false,false)))) (b := b.2 (true,true,false))
      (by rw [zero,one];decide)
  have change : u false = true := by
    cases z : u false
    · exact (inv (funext fun i => by rw [phase diff i,z,Bool.false_xor];rfl)).elim
    rfl
  have need : (r false && !s (t.2 (false,false,false))) = true := by
    cases h : (r false && !s (t.2 (false,false,false)))
    · rw [h,change] at zero
      contradiction
    rfl
  have paid := hr.resolve_left (by
    intro is
    rw [is] at need
    contradiction)
  obtain ⟨ab,ac,bc⟩ := axis_cost m
  rw [sh.first] at hs hv
  rw [sh.left] at hu
  have free : ¬Paid E (middle false) :=
    fun ht => paid.at_most_two (hu.resolve_left inv) ht len ab ac bc
  rw [hv.resolve_right free] at pivot
  rw [hs.resolve_right free,show id (t.2 (false,false,false)) = true from pivot] at need
  simp at need

theorem no_disjunction (g : ForkOr E false t b d) (sh : Shape c t b d)
    (len : E.length ≤ 2) : False := by
  obtain ⟨u,v,hu,hv,ans⟩ := g.fixed sh len
  have dis (i j) : u (b.2 (i,j,false)) = (i || j) := by
    simpa [goal,disj,invert,X,Y,Z] using (ans i j false).symm
  have pivot : v (t.2 (false,false,false)) = true := by
    have h := ans false false true
    rw [(From.planar g.first g.left).2 false false true,g.first.planar.2 false false true,
      dis,goal.pivot] at h
    simpa using h.symm
  rcases bottom_read g sh with k|⟨a,m,k⟩
  · obtain ⟨x,y,hx,hy,e⟩ := same_gate k (· && ·) (by intro i j k;rw [sh.left];rfl)
      ⟨⟨true,by decide⟩,⟨true,by decide⟩⟩
    rw [sh.left] at hu
    apply cannot_spend hx hy hu len (swap_corner (fun i j => by rw [← e i j false,dis])) xy
    · exact fun h => Bool.false_ne_true ((h (false,false,false) (true,false,false)).mpr rfl)
    exact fun h => Bool.false_ne_true ((h (false,false,false) (false,true,false)).mpr rfl)
  exact shared_forbidden g sh len m k hu hv dis pivot

theorem no_parallel (h : Parallel E) (len : E.length ≤ 2) : False := by
  obtain ⟨F,e,p,_,_,_,g⟩ := parallel_normal h
  obtain ⟨_,sh⟩ := g.shape
  rw [← e] at len
  cases p
  · exact no_disjunction g sh len
  exact no_conjunction g sh len

theorem three_changes (h : Build E threshold basic 4) : 3 ≤ E.length := by
  rcases h.branches with u|u
  · have k : ¬ E.length ≤ 2 := no_parallel u
    omega
  exact (no_nested u).elim

#print axioms three_changes

end KnuthNet.Restriction.Edit
