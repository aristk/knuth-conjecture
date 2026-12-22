import KnuthConjecture.Network.ReadTree

set_option autoImplicit false

/-! # Splitting a formula at the last gate with data on both sides

Above this gate only the distinguished input can occur. If both
restrictions are nonconstant, all those gates act by phases. A
different phase on the two restrictions costs an occurrence.
-/

namespace KnuthNet.Restriction

variable {α β : Type} {L R T : List (α → Bool)} {a b c f : α → Bool} {k d : Nat}

def Both (c f : α → Bool) : Prop :=
  ∀ p, ∃ x y, c x = p ∧ c y = p ∧ f x ≠ f y

def Fork (c f : α → Bool) (L R : List (α → Bool)) (k : Nat) : Prop :=
  ∃ (a b : α → Bool) (l r : Nat) (q : Bool → Bool → Bool) (p : Bool),
    Tree c L l a ∧ Tree c R r b ∧ l+r ≤ k ∧ (p = true → l+r < k) ∧
    ∀ x, q (a x) (b x) = xor (p && c x) (f x)

def Split (c f : α → Bool) (L : List (α → Bool)) (k : Nat) : Prop :=
  ∃ A B, L.Perm (A ++ B) ∧ 0 < A.length ∧ A.length ≤ B.length ∧ Fork c f A B k

theorem Fork.pull (h : Fork c f L R k) (t : β → α) :
    Fork (c ∘ t) (f ∘ t) (Restriction.pull t L) (Restriction.pull t R) k := by
  obtain ⟨_,_,_,_,q,p,hl,hr,le,lt,e⟩ := h
  exact ⟨_,_,_,_,q,p,hl.pull t,hr.pull t,le,lt,fun _ => e _⟩

theorem Fork.swap (h : Fork c f L R k) : Fork c f R L k := by
  obtain ⟨_,_,_,_,q,p,hl,hr,le,lt,e⟩ := h
  exact ⟨_,_,_,_,fun x y => q y x,p,hr,hl,by omega,fun he => by have := lt he; omega,e⟩

theorem Tree.agree (t : Tree c L k f) {x y : α}
    (ctrl : 0 < k → c x = c y) (data : ∀ a ∈ L, a x = a y) : f x = f y := by
  induction t with
  | leaf a u => exact congrArg u (data _ List.mem_cons_self)
  | mark u => exact congrArg u (ctrl (by decide))
  | fork q _ _ p ih jh =>
    have i := ih (fun _ => ctrl (by omega))
      (fun _ hm => data _ (p.mem_iff.mpr (List.mem_append_left _ hm)))
    have j := jh (fun _ => ctrl (by omega))
      (fun _ hm => data _ (p.mem_iff.mpr (List.mem_append_right _ hm)))
    simp only [pair,i,j]

theorem Tree.single (t : Tree c [a] k f) {x y : α}
    (ctrl : 0 < k → c x = c y) (data : a x = a y) : f x = f y :=
  t.agree ctrl (fun _ hm => List.mem_singleton.mp hm ▸ data)

theorem Tree.used (t : Tree c L k f) : 0 < L.length + k := by
  induction t with
  | leaf => simp
  | mark => simp
  | fork _ _ _ p _ _ =>
    rw [p.length_eq,List.length_append]
    omega

private theorem Split.lift (h : Split c b L d) (lt : d < k) (u : Bool → Bool)
    (e : ∀ x, f x = xor (u (c x)) (b x)) : Split c f L k := by
  obtain ⟨A,B,hp,ha,hb,a,b,l,r,q,p,hl,hr,le,_,eq⟩ := h
  refine ⟨A,B,hp,ha,hb,a,b,l,r,fun x y => xor (u false) (q x y),
    xor p (xor (u false) (u true)),hl,hr,by omega,fun _ => by omega,fun x => ?_⟩
  simp only [eq,e]
  cases c x <;> simp only [Bool.and_false,Bool.and_true,Bool.false_xor,
    Bool.xor_left_comm,Bool.xor_comm,Bool.xor_self]

private theorem unroll (q : Bool → Bool → Bool) (t : Tree c [] k a)
    (h : Both c (pair q a b)) : Both c b ∧
      ∃ u : Bool → Bool, ∀ x, pair q a b x = xor (u (c x)) (b x) := by
  have one (p) : (∃ x y, c x = p ∧ c y = p ∧ b x ≠ b y) ∧
      ∃ z, ∀ x, c x = p → pair q a b x = xor z (b x) := by
    obtain ⟨x,y,hx,hy,ne⟩ := h p
    have eq (w) (hw : c w = p) : a w = a x :=
      t.agree (fun _ => hw.trans hx.symm) (by simp)
    simp only [pair,eq y hy] at ne
    have n : b x ≠ b y := fun e => ne (congrArg (q _) e)
    have n' : q (a x) true = !(q (a x) false) := by
      apply Bool.eq_not_of_ne
      intro id
      apply ne
      cases b x <;> cases b y <;> simp [id]
    refine ⟨⟨_,_,hx,hy,n⟩,q (a x) false,fun w hw => ?_⟩
    rw [pair,eq w hw]
    cases b w <;> simp [n']
  obtain ⟨u,hu⟩ := (one false).2
  obtain ⟨v,hv⟩ := (one true).2
  refine ⟨fun p => (one p).1,fun p => if p then v else u,fun x => ?_⟩
  cases e : c x
  · exact hu _ e
  exact hv _ e

theorem Tree.split (t : Tree c L k f) (size : 2 ≤ L.length) (h : Both c f) :
    Split c f L k := by
  induction t with
  | leaf | mark => contradiction
  | @fork A B T m n a b q t u p ih jh =>
    by_cases ha : A = []
    · subst A
      obtain ⟨both,v,e⟩ := unroll q t h
      have i := jh (by rw [p.length_eq,List.nil_append] at size; exact size) both
      obtain ⟨X,Y,z,w,r,s⟩ := i.lift (k := m+n) (by have := t.used; simp at this; omega) v e
      exact ⟨_,_,p.trans z,w,r,s⟩
    by_cases hb : B = []
    · subst B
      obtain ⟨both,v,e⟩ := unroll (b := a) (fun x y => q y x) u h
      rw [List.append_nil] at p
      have i := ih (by rw [p.length_eq] at size;exact size) both
      obtain ⟨X,Y,z,w,r,s⟩ := i.lift (k := m+n) (by have := u.used; simp at this; omega) v e
      exact ⟨_,_,p.trans z,w,r,s⟩
    have fork : Fork c (pair q a b) A B (m+n) :=
      ⟨a,b,m,n,q,false,t,u,Nat.le_refl _,by simp,fun _ => (Bool.false_xor _).symm⟩
    rcases Nat.le_total A.length B.length with le|le
    · exact ⟨A,B,p,List.length_pos_iff.mpr ha,le,fork⟩
    exact ⟨B,A,p.trans List.perm_append_comm,List.length_pos_iff.mpr hb,le,fork.swap⟩

end KnuthNet.Restriction
