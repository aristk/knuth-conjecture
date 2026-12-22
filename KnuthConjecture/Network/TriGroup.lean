import KnuthConjecture.Network.DataGate

set_option autoImplicit false

/-! # Three disjoint groups of one or two inputs -/

namespace KnuthNet.Restriction.Three

open KnuthMatrix KnuthChart TableSearch

abbrev Duo := Bool × Bool

structure Group where
  left : Nat
  right : Nat
  paired : Bool
  phase : Bool

namespace Group

def rest (a : Group) : List Nat := if a.paired then [a.right] else []
def names (a : Group) := a.left :: a.rest

def value (a : Group) (x : Duo) :=
  xor a.phase (x.1 && (if a.paired then x.2 else true))

def flip (a : Group) := {a with left := a.right, right := a.left}

theorem flip_names {a : Group} (h : a.paired = true) : a.names.Perm a.flip.names := by
  simp only [names,rest,flip,h,ite_true]
  exact .swap _ _ _

theorem flip_value {a : Group} (h : a.paired = true) (x : Duo) :
    a.value x.swap = a.flip.value x := by simp [value,flip,h,Bool.and_comm]

end Group

abbrev Word := Duo × Duo × Duo

def A (x : Word) : Duo := x.1
def B (x : Word) : Duo := x.2.1
def C (x : Word) : Duo := x.2.2

def answer (k : Int) (x y z : Bool) :=
  decide ((k + signZ x + signZ y + signZ z) % 3 = 0)

def goal (a b c : Group) (k : Int) (t : Word) :=
  answer k (a.value (A t)) (b.value (B t)) (c.value (C t))

def Input (v : Values) (row : Word → Bits) (i : Nat) (x : Word → Bool) :=
  ∃ p, ∀ t, v (row t) i = xor p (x t)

def Present (v : Values) (row : Word → Bits) (a : Group) (x : Word → Duo) :=
  Input v row a.left (fun t => (x t).1) ∧
  (a.paired = true → Input v row a.right (fun t => (x t).2))

structure Pattern (D : Domain) (s : Sig) (v : Values) (U : List Nat) (G : Program)
    (o : Nat) (a b c : Group) (k : Int) extends Active D s U G v o where
  size : G.length ≤ U.length
  perm : U.Perm (a.names ++ b.names ++ c.names)
  row : Word → Bits
  valid : ∀ t, D (row t)
  fst : Present v row a A
  snd : Present v row b B
  thd : Present v row c C
  out : ∀ t, s (row t) = goal a b c k t

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j : Nat} {a b c : Group} {k : Int} {g : Box}

theorem answer.swap (k x y z) : answer k x y z = answer k y x z := by
  unfold answer
  rw [Int.add_right_comm k]

theorem answer.last (k x y z) : answer k x y z = answer k x z y := by
  unfold answer
  rw [Int.add_right_comm (k + _)]

theorem Input.comp {r : Word → Bits} {x : Word → Bool} (h : Input v r i x) (t : Word → Word) :
    Input v (r ∘ t) i (x ∘ t) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun _ => hp _⟩

theorem Present.comp {r : Word → Bits} {x : Word → Duo} (h : Present v r a x) (t : Word → Word) :
    Present v (r ∘ t) a (x ∘ t) :=
  ⟨h.1.comp t,fun ha => (h.2 ha).comp t⟩

namespace Pattern

variable (h : Pattern D s v U G o a b c k)

def swap : Pattern D s v U G o b a c k :=
  let t (r : Word) : Word := (B r,A r,C r)
  ⟨h.toActive,h.size,h.perm.trans (List.perm_append_comm.append_right _),h.row ∘ t,
    fun _ => h.valid _,h.snd.comp t,h.fst.comp t,h.thd.comp t,
    fun r => (h.out (t r)).trans (answer.swap _ _ _ _)⟩

def last : Pattern D s v U G o a c b k :=
  let t (r : Word) : Word := (A r,C r,B r)
  ⟨h.toActive,h.size,h.perm.trans (by
    simp only [List.append_assoc]; exact List.perm_append_comm.append_left _),h.row ∘ t,
    fun _ => h.valid _,h.fst.comp t,h.thd.comp t,h.snd.comp t,
    fun r => (h.out (t r)).trans (answer.last _ _ _ _)⟩

def flip (ha : a.paired = true) : Pattern D s v U G o a.flip b c k :=
  let t (r : Word) : Word := ((A r).swap,B r,C r)
  ⟨h.toActive,h.size,h.perm.trans (((Group.flip_names ha).append_right _).append_right _),
    h.row ∘ t,fun _ => h.valid _,⟨(h.fst.2 ha).comp t,fun _ => h.fst.1.comp t⟩,
    h.snd.comp t,h.thd.comp t,fun r => (h.out (t r)).trans (congrArg
      (fun x => answer k x (b.value (B r)) (c.value (C r))) (Group.flip_value ha _))⟩

end Pattern

end KnuthNet.Restriction.Three
