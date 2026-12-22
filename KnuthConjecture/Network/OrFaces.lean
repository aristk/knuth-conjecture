import KnuthConjecture.Network.OrRoot

set_option autoImplicit false

/-! # The first and last gates on the majority restriction -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix KnuthChart

variable {E : Cost} {a b d t : Signal} {p c : Bool}

def cross (c i j : Bool) := if c then i || j else xor i j

def bottom : TB := fun x => X x && Y x
def middle (c : Bool) : TB := fun x => cross c (X x) (Y x)
def side (c : Bool) : TB := fun x => Z x && middle c x

structure Shape (c : Bool) (t b d : Signal) : Prop where
  left : b.1 = bottom
  first : t.1 = middle c
  right : d.1 = side c

theorem cross.zero (c : Bool) : cross c false false = false := by cases c <;> rfl
theorem cross.off (c i : Bool) : cross c i (!i) = true := by
  cases i <;> simp [cross]

theorem ForkOr.shape (h : ForkOr E p t b d) : ∃ c, Shape c t b d := by
  obtain ⟨q,eq⟩ := h.right.base
  have bt := (From.planar h.first h.left).1
  have tt := h.first.planar.1
  have f := faces_of_gates bt tt (q := q) eq h.low
  have zero (k) : q k false = false := by
    have e := f.diag false k
    rw [h.zero] at e
    exact (Bool.or_eq_false_iff.mp e).2
  have off (i) : b.1 (i,!i,false) = false ∧ t.1 (i,!i,false) = true := by
    have e := f.off i false
    refine ⟨(Bool.or_eq_false_iff.mp e).1,?_⟩
    have z := f.slope i
    cases he : t.1 (i,!i,false) with
    | false => exact (z (by rw [he,zero,zero])).elim
    | true => rfl
  have op (k) : q k true = k := by
    have v := f.off false k
    rw [(off false).1,(off false).2,Bool.false_or] at v
    exact v
  have low (i) : q false i = false := by cases i;exact zero _;exact op _
  have top : b.1 (true,true,false) = true := by
    have e := f.diag true false
    rw [low,Bool.or_false] at e
    exact e
  let c := t.1 (true,true,false)
  have both : t.1 = middle c := by
    funext ⟨i,j,k⟩
    rw [tt i j k]
    by_cases same : i = j
    · subst j
      cases i
      · exact h.zero.trans (cross.zero _).symm
      change c = cross c true true
      cases c <;> rfl
    rw [Bool.eq_not_of_ne (Ne.symm same)]
    exact (off i).2.trans (cross.off _ _).symm
  refine ⟨c,?_,both,?_⟩
  · funext ⟨i,j,k⟩
    rw [bt i j k]
    by_cases same : i = j
    · subst j
      cases i
      · exact (Bool.or_eq_false_iff.mp (f.diag false false)).1
      exact top
    rw [Bool.eq_not_of_ne (Ne.symm same),(off i).1]
    simp [bottom,X,Y]
  have e (k i) : q k i = (k && i) := by
    cases i
    · simpa using zero k
    simpa using op k
  funext x
  rw [eq,e,both]
  rfl

theorem ForkOr.first_high (h : ForkOr E p t b d) (s : Shape c t b d) :
    ∃ u v, May E X u ∧ May E Y v ∧
      ∀ i j k, t.2 (i,j,k) = cross c (u i) (v j) := by
  exact same_gate h.first _ (by intro i j k;rw [s.first];rfl)
    ⟨⟨false,by simp [cross]⟩,⟨false,by simp [cross]⟩⟩

theorem ForkOr.right_high (h : ForkOr E p t b d) (s : Shape c t b d) :
    ∃ u v, May E Z u ∧ May E t.1 v ∧
      ∀ i j k, d.2 (i,j,k) = (u k && v (t.2 (i,j,k))) := by
  obtain ⟨q,eq,k⟩ := h.right.normal
  have op (z i : Bool) : q z i = (z && i) := by
    have m : cross c false i = i := by simp [cross]
    have e := eq (false,i,z)
    rw [s.right,s.first] at e
    change (z && cross c false i) = q z (cross c false i) at e
    rw [m] at e
    exact e.symm
  rw [show q = (· && ·) from funext fun _ => funext fun _ => op _ _] at k
  obtain ⟨u,v,x,y,w⟩ := k ⟨⟨true,by decide⟩,⟨true,by decide⟩⟩
  exact ⟨_,_,x,y,fun _ _ _ => w _⟩

end KnuthNet.Restriction.Edit
