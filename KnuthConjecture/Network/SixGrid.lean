import KnuthConjecture.Network.OddSeven

set_option autoImplicit false

/-! # Six signs with prescribed product

Use the first five bits as independent coordinates. The missing
sign can be any of the six, including an additional read. -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

abbrev Quint := Bool × Quad

def Q (x : Quint) := x.1
def quint := Q :: pull Prod.snd quad
def extra (p : Bool) := product p quint
def six (p : Bool) := extra p :: quint
def checkSix (p c : Bool) := sumTest c (six p)
def pure (p : Bool) : Quint := (p,p,p,p,p)

variable {α β : Type} {L R : List (α → Bool)} {p c : Bool}

theorem quint_read {T : List (β → Bool)} (hl : T.length = 5) :
    ∃ t : β → Quint, pull t quint = T := by
  cases T with
  | nil => contradiction
  | cons a T =>
    obtain ⟨t,h⟩ := quad_read (Nat.succ.inj hl)
    exact ⟨fun i => (a i,t i),congrArg (List.cons a) h⟩

theorem product.first {a : α → Bool} (h : (product p L :: L).Perm (a :: R)) :
    product p R = a := by
  have hh := product.perm h p
  funext x
  have ho := congrFun hh x
  change xor p (xor (xor p _) _) = xor p (xor (a x) _) at ho
  simp only [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at ho
  unfold product
  exact bxor_false145 (by simp only [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc] at *; exact ho.symm)

theorem quint_symm (p c) : Exchangeable (checkSix p c) quint := by
  apply Exchangeable.of_perm
  intro T hp
  obtain ⟨t,h⟩ := quint_read (hp.length_eq.symm.trans rfl)
  have he : pull t (six p) = extra p :: T := by
    change (product p quint ∘ t) :: pull t quint = _
    rw [product.pull,h,← product.perm hp]
    rfl
  refine ⟨_,h,?_⟩
  rw [checkSix,sumTest.pull,he]
  exact sumTest.perm (hp.symm.cons _) _

theorem six_read {a : α → Bool} (h : product p R = a) (len : R.length = 5) :
    ∃ t : α → Quint, pull t (six p) = a :: R := by
  obtain ⟨t,e⟩ := quint_read len
  refine ⟨t,?_⟩
  change (product p quint ∘ t) :: pull t quint = _
  rw [product.pull,e,h]

theorem six_symm (p c) : Exchangeable (checkSix p c) (six p) := by
  apply Exchangeable.of_perm
  intro T hp
  cases T with
  | nil => have := hp.length_eq; contradiction
  | cons a R =>
    obtain ⟨t,h⟩ := six_read (product.first (L := quint) (p := p) hp)
      (Nat.succ.inj hp.length_eq.symm)
    refine ⟨t,h,?_⟩
    rw [checkSix,sumTest.pull,h]
    exact sumTest.perm hp.symm _

def opposite (x : Quad) : Quad := (!W x,!A x,!B x,!C x)

def negList (L : List (α → Bool)) := L.map (fun h => fun x => !(h x))

theorem negList.sum (L : List (α → Bool)) (x : α) :
    ((negList L).map (fun h => signZ (h x))).sum = -(L.map (fun h => signZ (h x))).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change signZ (!(a x)) + ((negList L).map (fun h => signZ (h x))).sum =
      -(signZ (a x) + (L.map (fun h => signZ (h x))).sum)
    rw [signZ_not,ih];omega

theorem Lower.all_neg {f : α → Bool} {d : Nat} (h : Lower f L d) : Lower f (negList L) d := by
  refine ⟨h.changes,?_⟩
  intro D s v U G o ch snd ans nd m
  let l i x := !(m.label i x)
  refine h.cost ch snd ans nd ⟨m.row,m.valid,l,?_,?_,m.out⟩
  · have pm := m.perm.map (fun h => fun x => !(h x))
    simp [negList,List.map_map,Function.comp_def] at pm
    exact pm
  intro i hi
  obtain ⟨p,hp⟩ := m.read i hi
  exact ⟨!p,fun x => by simp [l,hp]⟩

end KnuthNet.Restriction
