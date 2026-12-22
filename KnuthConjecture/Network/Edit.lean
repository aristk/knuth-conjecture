import KnuthConjecture.Network.OddFour

set_option autoImplicit false

/-! # Two restrictions of the same network

Keep the value of each wire on two restrictions. On a wire leaving
a reader of the control the second restriction may apply a different
unary map. All readers of the resulting signal can share that change.
The list E charges a change to the original signal, up to phase. -/

namespace KnuthNet.Restriction.Edit

abbrev Bit (α : Type) := α → Bool
abbrev Twin (α : Type) := Bit α × Bit α
abbrev Marks (α : Type) := List (Bit α)

variable {α β : Type} {x y z : Bit α} {E F : Marks α} {a b d : Twin α}
    {L R : List (Twin α)} {p q : Bool → Bool → Bool} {u v : Bool → Bool}

/-- Agreement of the two partitions of the assignment space. -/
def EqualCuts (x y : Bit α) := ∀ i j, x i = x j ↔ y i = y j

def Paid (E : Marks α) (x : Bit α) := ∃ y ∈ E, EqualCuts x y

def May (E : Marks α) (x : Bit α) (u : Bool → Bool) := u = id ∨ Paid E x

def Tap (E : Marks α) (a b : Twin α) :=
  ∃ (u v : Bool → Bool), b.1 = u ∘ a.1 ∧ b.2 = v ∘ a.2 ∧ (u = v ∨ Paid E a.1)

def Gate (E : Marks α) (a b d : Twin α) :=
  ∃ x y q, Tap E a x ∧ Tap E b y ∧
    d.1 = pair q x.1 y.1 ∧ d.2 = pair q x.2 y.2

def From (E : Marks α) (L : List (Twin α)) (d : Twin α) :=
  ∃ a ∈ L, ∃ b ∈ L, Gate E a b d

def End (E : Marks α) (L : List (Twin α)) (d : Twin α) :=
  ∃ a ∈ L, Tap E a d

inductive Build (E : Marks α) (f : Twin α) : List (Twin α) → Nat → Prop
  | stop {L : List (Twin α)} (h : End E L f) : Build E f L 0
  | more {L : List (Twin α)} {g : Twin α} {n : Nat} (h : From E L g) (k : Build E f (g :: L) n) : Build E f L (n+1)

theorem EqualCuts.symm (h : EqualCuts x y) : EqualCuts y x := fun i j => (h i j).symm

theorem EqualCuts.trans (h : EqualCuts x y) (k : EqualCuts y z) : EqualCuts x z :=
  fun i j => (h i j).trans (k i j)

theorem Paid.mono (h : Paid E x) (le : E ⊆ F) : Paid F x := by
  obtain ⟨y,hy,eq⟩ := h
  exact ⟨y,le hy,eq⟩

theorem Paid.move (h : Paid E x) (e : EqualCuts x y) : Paid E y := by
  obtain ⟨z,hz,eq⟩ := h
  exact ⟨_,hz,e.symm.trans eq⟩

theorem Paid.at_most_two (hx : Paid E x) (hy : Paid E y) (hz : Paid E z)
    (len : E.length ≤ 2) (xy : ¬EqualCuts x y) (xz : ¬EqualCuts x z)
    (yz : ¬EqualCuts y z) : False := by
  obtain ⟨a,ma,ea⟩ := hx
  obtain ⟨b,mb,eb⟩ := hy
  obtain ⟨c,mc,ec⟩ := hz
  have ab : a ≠ b := fun e => xy (ea.trans (e ▸ eb.symm))
  have ac : a ≠ c := fun e => xz (ea.trans (e ▸ ec.symm))
  have bc : b ≠ c := fun e => yz (eb.trans (e ▸ ec.symm))
  classical
  have la := (List.perm_cons_erase ma).length_eq
  have lb := (List.perm_cons_erase ((List.mem_erase_of_ne ab.symm).mpr mb)).length_eq
  have lc := List.length_pos_iff.mpr (List.ne_nil_of_mem
    ((List.mem_erase_of_ne bc.symm).mpr ((List.mem_erase_of_ne ac.symm).mpr mc)))
  rw [List.length_cons] at la lb
  omega

theorem Tap.refl (a : Twin α) : Tap E a a := ⟨id,id,rfl,rfl,.inl rfl⟩

theorem Tap.mono (h : Tap E a b) (le : E ⊆ F) : Tap F a b := by
  obtain ⟨r,s,e,d,u⟩ := h
  exact ⟨r,s,e,d,u.imp_right (fun k => k.mono le)⟩

theorem Tap.map (h : Tap E a b) (u : Bool → Bool) :
    Tap E a (u ∘ b.1,u ∘ b.2) := by
  obtain ⟨r,s,e,d,v⟩ := h
  refine ⟨u ∘ r,u ∘ s,?_,?_,v.imp_left (congrArg (u ∘ ·))⟩
  · rw [e]; rfl
  rw [d]; rfl

theorem Tap.mark (h : Tap E a b) (u v : Bool → Bool) :
    Tap (a.1 :: E) a (u ∘ b.1,v ∘ b.2) := by
  obtain ⟨r,s,e,d,_⟩ := h
  refine ⟨u ∘ r,v ∘ s,?_,?_,.inr ⟨_,List.mem_cons_self,fun _ _ => Iff.rfl⟩⟩
  · rw [e]; rfl
  rw [d]; rfl

theorem Gate.mono (h : Gate E a b d) (le : E ⊆ F) : Gate F a b d := by
  obtain ⟨x,y,q,u,v,e⟩ := h
  exact ⟨_,_,q,u.mono le,v.mono le,e⟩

theorem Gate.swap (h : Gate E a b d) : Gate E b a d := by
  obtain ⟨x,y,q,u,v,e⟩ := h
  exact ⟨_,_,fun x y => q y x,v,u,e⟩

theorem From.mono (h : From E L d) (le : E ⊆ F) (sub : L ⊆ R) : From F R d := by
  obtain ⟨_,ha,_,hb,g⟩ := h
  exact ⟨_,sub ha,_,sub hb,g.mono le⟩

theorem From.copy (ha : a ∈ L) : From E L a :=
  ⟨_,ha,_,ha,_,_,fun x _ => x,Tap.refl _,Tap.refl _,rfl,rfl⟩

theorem Build.mono {n : Nat} (h : Build E d L n) (le : E ⊆ F) (sub : L ⊆ R) :
    Build F d R n := by
  induction h generalizing R with
  | stop h =>
    obtain ⟨a,m,t⟩ := h
    exact .stop ⟨_,sub m,t.mono le⟩
  | more h _ ih => exact .more (h.mono le sub) (ih (List.cons_subset_cons _ sub))

end KnuthNet.Restriction.Edit
