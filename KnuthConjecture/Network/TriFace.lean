import KnuthConjecture.Network.TriGroup

set_option autoImplicit false

/-! # Leaving one argument free in each group -/

namespace KnuthNet.Restriction.Three

open KnuthMatrix KnuthChart TableSearch

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {a b c : Group} {k : Int} {g : Box}

open Block

def turn (k : Int) := decide (k % 3 = 1)
def unbalanced (k : Int) := decide (k % 3 ≠ 0)

theorem normalized (k : Int) (x y z : Bool) :
    answer k (xor (turn k) x) (xor (turn k) y) (xor (turn k) z) =
      test (unbalanced k) x y z := by
  have lu := Bool.toNat_le x
  have lv := Bool.toNat_le y
  have lw := Bool.toNat_le z
  rw [Bool.eq_iff_iff]
  by_cases h : k % 3 = 0
  · simp [answer,turn,test,unbalanced,h,sign_num,agree3,num_eq x,num_eq y]
    omega
  by_cases e : k % 3 = 1
  · simp [answer,turn,e,test,unbalanced,signZ_not,single]
    rw [sign_num x,sign_num y,sign_num z]
    omega
  simp [answer,turn,e,test,unbalanced,h,sign_num,single]
  omega

def Group.onEdge (a : Group) (x : Bool) : Duo := (xor a.phase x,true)

theorem Group.transmit (a : Group) (x : Bool) : a.value (a.onEdge x) = x := by
  simp [value,onEdge]

def face (a b c : Group) (t : Trio) : Word :=
  (a.onEdge (X t),b.onEdge (Y t),c.onEdge (Z t))

def orient (k : Int) (t : Trio) : Trio :=
  (xor (turn k) (X t),xor (turn k) (Y t),xor (turn k) (Z t))

def kept (a b c : Group) := [a.left,b.left,c.left]
def marked (a b c : Group) := a.rest ++ b.rest ++ c.rest

theorem Pattern.split (h : Pattern D s v U G o a b c k) :
    U.Perm (kept a b c ++ marked a b c) := by
  apply h.perm.trans
  simp only [kept,marked,Group.names,List.cons_append,List.nil_append,List.append_assoc]
  apply List.Perm.cons
  apply List.Perm.trans List.perm_middle
  apply List.Perm.cons
  rw [← List.append_assoc,← List.append_assoc]
  exact List.perm_middle

theorem Present.right {r : Word → Bits} {x : Word → Duo} (h : Present v r a x)
    {α : Type} (t : α → Word) (f : ∀ u, (x (t u)).2 = true)
    (hi : i ∈ a.rest) : ∃ p, ∀ u, v (r (t u)) i = p := by
  by_cases e : a.paired = true
  · have eq : i = a.right := by simpa [Group.rest,e] using hi
    obtain ⟨p,hp⟩ := h.2 e
    exact ⟨xor p true,fun u => by rw [eq,hp]; exact congrArg (xor p) (f u)⟩
  simp [Group.rest,e] at hi

namespace Pattern

variable (h : Pattern D s v U G o a b c k)
include h

theorem edge_const (hi : i ∈ marked a b c) :
    ∃ p, ∀ u, v (h.row (face a b c u)) i = p := by
  rcases List.mem_append.mp hi with h'|h'
  · rcases List.mem_append.mp h' with l|l
    · exact h.fst.right _ (fun _ => rfl) l
    exact h.snd.right _ (fun _ => rfl) l
  exact h.thd.right _ (fun _ => rfl) h'

theorem edge_value (t : Trio) :
    s (h.row (face a b c t)) = answer k (X t) (Y t) (Z t) := by
  simp [h.out,goal,face,A,B,C,Group.transmit]

theorem edge_read :
    ∃ label : Nat → Trio → Bool, (kept a b c).map label = trio ∧
      ∀ i ∈ kept a b c, ∃ p, ∀ t, v (h.row (face a b c t)) i = xor p (label i t) := by
  have n := (List.nodup_append.mp (h.split.nodup_iff.mp h.nd)).1
  simp [kept] at n
  let f (i : Nat) := if i = a.left then X else if i = b.left then Y else Z
  have ea : f a.left = X := by simp [f]
  have eb : f b.left = Y := by simp [f,Ne.symm n.1.1]
  have ec : f c.left = Z := by simp [f,Ne.symm n.1.2,Ne.symm n.2]
  refine ⟨f,by simp [kept,ea,eb,ec,trio],?_⟩
  intro i hi
  simp [kept] at hi
  rcases hi with rfl|rfl|rfl
  · obtain ⟨p,hp⟩ := h.fst.1
    exact ⟨xor p a.phase,fun _ => by rw [hp,ea,Bool.xor_assoc]; rfl⟩
  · obtain ⟨p,hp⟩ := h.snd.1
    exact ⟨xor p b.phase,fun _ => by rw [hp,eb,Bool.xor_assoc]; rfl⟩
  obtain ⟨p,hp⟩ := h.thd.1
  exact ⟨xor p c.phase,fun _ => by rw [hp,ec,Bool.xor_assoc]; rfl⟩

end Pattern

end KnuthNet.Restriction.Three
