import KnuthConjecture.Network.Move
import KnuthConjecture.Network.Op

set_option autoImplicit false

/-!
# The acyclic part of a computation

The available names grow at the head of the list. An input port
is a use of an available name, including a possible use at the
answer. Gates have distinct output names. Wires and the answer
are interpreted up to phase.
-/

namespace KnuthNet

open KnuthMatrix

structure Box where
  dst : Nat
  a : Nat
  b : Nat
  conj : Bool
  deriving DecidableEq

abbrev Program := List Box
abbrev Wiring := Nat → Option Nat

def Box.ok (g : Box) (D : Domain) (v : Values) : Prop :=
  Op D g.conj (wire v g.a) (wire v g.b) (wire v g.dst)

def ids (G : Program) : List Nat := G.map Box.dst

def refs : Program → Nat → List Nat
  | [], o => [o]
  | g :: G, o => g.a :: g.b :: refs G o

def ports (U : List Nat) (G : Program) (o : Nat) : List Nat :=
  (refs G o).filter (fun i => U.contains i)

def Chain : List Nat → Program → Nat → Prop
  | U, [], o => o ∈ U
  | U, g :: G, o => g.a ∈ U ∧ g.b ∈ U ∧ g.dst ∉ U ∧ Chain (g.dst :: U) G o

def Sound (D : Domain) (v : Values) (G : Program) : Prop := ∀ g ∈ G, g.ok D v

def Live (G : Program) (o : Nat) : Prop := ∀ g ∈ G, g.dst ∈ refs G o

def Box.image (g : Box) (f : Wiring) : Option Box :=
  match f g.a, f g.b with
  | some a, some b => some { g with a := a, b := b }
  | _, _ => none

def rewrite (f : Wiring) (G : Program) : Program := G.filterMap (fun g => g.image f)

/-- A box with an unmarked pair remains. With one mark it either
transmits the other wire or becomes constant. -/
def Box.step (g : Box) (f : Wiring) : Prop :=
  match f g.a, f g.b with
  | some _, some _ => f g.dst = some g.dst
  | some a, none => f g.dst = some a ∨ f g.dst = none
  | none, some b => f g.dst = some b ∨ f g.dst = none
  | none, none => f g.dst = none

def Action (f : Wiring) (G : Program) : Prop := ∀ g ∈ G, g.step f

def Faithful (D : Domain) (v : Values) (f : Wiring) (U : List Nat) : Prop :=
  ∀ i ∈ U, Same D (wire v i) (signal v (f i))

def Arrives (f : Wiring) (U V : List Nat) : Prop :=
  ∀ i ∈ U, ∀ j, f i = some j → j ∈ V

variable {U V : List Nat} {G H : Program} {o i : Nat} {g : Box}
    {v : Values} {D E : Domain} {f : Wiring}

theorem mem_ids : i ∈ ids G ↔ ∃ g ∈ G, g.dst = i := List.mem_map

#print axioms mem_ids

theorem mem_ports : i ∈ ports U G o ↔ i ∈ refs G o ∧ i ∈ U := by
  simp [ports]

#print axioms mem_ports

theorem count_ports (hi : i ∈ U) (G : Program) (o : Nat) :
    (ports U G o).count i = (refs G o).count i :=
  count_filter_keep (f := fun j => U.contains j) (by simp [hi]) _

#print axioms count_ports

theorem length_refs (G : Program) (o : Nat) : (refs G o).length = 2 * G.length + 1 := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    simp only [refs, List.length_cons, ih]
    omega

#print axioms length_refs

theorem answer_ref (G : Program) (o : Nat) : o ∈ refs G o := by
  induction G with
  | nil => exact List.mem_cons_self
  | cons g G ih => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)

#print axioms answer_ref

theorem Chain.sep (h : Chain U G o) (hi : i ∈ U) : i ∉ ids G := by
  induction G generalizing U with
  | nil => simp [ids]
  | cons g G ih =>
    have hn : i ≠ g.dst := fun e => h.2.2.1 (e ▸ hi)
    exact fun hm => (List.mem_cons.mp hm).elim hn
      (ih h.2.2.2 (List.mem_cons_of_mem _ hi))

#print axioms Chain.sep

theorem Chain.nd (h : Chain U G o) : (ids G).Nodup := by
  induction G generalizing U with
  | nil => exact .nil
  | cons g G ih =>
    exact List.nodup_cons.mpr ⟨Chain.sep h.2.2.2 List.mem_cons_self, ih h.2.2.2⟩

#print axioms Chain.nd

theorem Chain.names (h : Chain U G o) (hu : U.Nodup) : (U ++ ids G).Nodup :=
  List.nodup_append.mpr ⟨hu, h.nd, fun _ hi _ hj e => h.sep hi (e.symm ▸ hj)⟩

#print axioms Chain.names

theorem Chain.cover (h : Chain U G o) : ∀ i ∈ refs G o, i ∈ U ++ ids G := by
  induction G generalizing U with
  | nil =>
    intro i hi
    have e : i = o := List.mem_singleton.mp hi
    exact e.symm ▸ List.mem_append_left _ h
  | cons g G ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_append_left _ h.1
    rcases List.mem_cons.mp hi with rfl | hi
    · exact List.mem_append_left _ h.2.1
    exact List.perm_middle.mem_iff.mpr (ih h.2.2.2 _ hi)

#print axioms Chain.cover

theorem Chain.answer (h : Chain U G o) : o ∈ U ++ ids G := h.cover _ (answer_ref _ _)

#print axioms Chain.answer

theorem Chain.fresh (h : Chain U (g :: G) o) : g.dst ≠ g.a ∧ g.dst ≠ g.b :=
  ⟨fun e => h.2.2.1 (e.symm ▸ h.1), fun e => h.2.2.1 (e.symm ▸ h.2.1)⟩

#print axioms Chain.fresh

theorem Sound.tail (h : Sound D v (g :: G)) : Sound D v G :=
  fun _ hi => h _ (List.mem_cons_of_mem _ hi)

#print axioms Sound.tail

theorem Sound.head (h : Sound D v (g :: G)) : g.ok D v := h _ List.mem_cons_self

#print axioms Sound.head

theorem Sound.restrict (h : Sound D v G) (he : ∀ x, E x → D x) : Sound E v G :=
  fun _ hi => Op.restrict (h _ hi) he

#print axioms Sound.restrict

theorem Live.first (h : Live (g :: G) o) (hc : Chain U (g :: G) o) : g.dst ∈ refs G o := by
  have hm := h _ List.mem_cons_self
  exact (List.mem_cons.mp ((List.mem_cons.mp hm).resolve_left hc.fresh.1)).resolve_left hc.fresh.2

#print axioms Live.first

theorem Live.tail (h : Live (g :: G) o) (hc : Chain U (g :: G) o) : Live G o := by
  intro b hb
  have hm := h _ (List.mem_cons_of_mem _ hb)
  have he (i : Nat) (hi : i ∈ U) : b.dst ≠ i := fun e =>
    hc.sep hi (mem_ids.mpr ⟨b, List.mem_cons_of_mem _ hb, e⟩)
  exact (List.mem_cons.mp ((List.mem_cons.mp hm).resolve_left (he _ hc.1))).resolve_left
    (he _ hc.2.1)

#print axioms Live.tail

end KnuthNet
