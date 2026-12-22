import KnuthConjecture.Network.MajorityGate
import KnuthConjecture.Network.QuartetPorts
import KnuthConjecture.Network.PortBudget

set_option autoImplicit false

/-! # Reading the signals on equal controls in a circuit with three ANDs -/

namespace KnuthNet.Restriction.Majority

open KnuthMatrix KnuthChart

open Block TableSearch

variable {D : Domain} {s : Sig} {n : Net} {i j k : Nat} {N M T g : Box}
    {r : Model D s n.v n.X (Block.neg false) quint}

def value {U : List Nat} {v : Values} (r : Model D s v U (Block.neg false) quint) (k : Nat) :
    Fn := fun t => v (r.row (W t,W t,t.2)) k

structure Setup (n : Net) (r : Model D s n.v n.X (Block.neg false) quint)
    (i : Nat) (N : Box) : Prop where
  act : Active D s n.X n.G n.v n.o
  hi : i ∈ n.X
  label : r.label i = F
  gate : N ∈ n.G
  hand : N.conj = true
  read : N.reads i
  once : (refs n.G n.o).count i = 1
  count : (n.G.filter Box.conj).length = 3
  layout : ∀ g ∈ n.G, g.conj = false → (g.a ∈ n.X ∨ g.b ∈ n.X) ∧ AndInput n g.dst

variable (h : Setup n r i N)
include h

theorem Setup.sole : Sole n.G n.o i N := sole_of_count h.gate h.read h.once

theorem Setup.primary (hj : j ∈ n.X) (ne : j ≠ i) : Literal (value r j) := by
  obtain ⟨p,hp⟩ := r.read _ hj
  have mem : r.label j ∈ [Q,V,F,H,J] := r.perm.mem_iff.mpr (List.mem_map_of_mem hj)
  have no : r.label j ≠ F := fun e => ne (r.injective distinct hj h.hi (e.trans h.label.symm))
  simp only [List.mem_cons,List.not_mem_nil,or_false,no,false_or] at mem
  rcases mem with e|e|e|e
  · exact ⟨p,W,.inl rfl,funext fun t => by rw [value,hp,e];rfl⟩
  · exact ⟨p,W,.inl rfl,funext fun t => by rw [value,hp,e];rfl⟩
  · exact ⟨p,B,.inr (.inl rfl),funext fun t => by rw [value,hp,e];rfl⟩
  exact ⟨p,C,.inr (.inr (.inl rfl)),funext fun t => by rw [value,hp,e];rfl⟩

theorem Setup.other (hg : g ∈ n.G) (ne : g ≠ N) (rd : g.reads j) : j ≠ i :=
  fun eq => ne (h.sole.only _ hg (eq ▸ rd))

theorem Setup.step (hg : g ∈ n.G) (ex : g.conj = false) :
    ∃ k, g.reads k ∧ k ≠ i ∧ (∀ j, g.reads j → j ∉ n.X → j = k) ∧
      ∃ f, Literal f ∧ value r g.dst = add (value r k) f := by
  have ne : g ≠ N := fun e => by rw [e,h.hand] at ex;contradiction
  have op := h.act.sound _ hg
  rw [Box.ok,Op,ex] at op
  obtain ⟨d,hd⟩ := Same.phase op
  have eq (t) : value r g.dst t = xor d (xor (value r g.a t) (value r g.b t)) := hd _ (r.valid _)
  have l {k} (mem : k ∈ n.X) (read : g.reads k) : Literal (add (bit d) (value r k)) := by
    obtain ⟨a,u,hu,e⟩ := h.primary mem (h.other hg ne read)
    exact ⟨xor d a,u,hu,funext fun t => by simp [e,add,bit]⟩
  rcases (h.layout _ hg ex).1 with a|b
  · exact ⟨g.b,.inr rfl,h.other hg ne (.inr rfl),
      fun _ e out => e.resolve_left (fun f => out (f.symm ▸ a)),_,l a (.inl rfl),
      funext fun t => by rw [eq];simp [add,bit,Bool.xor_comm]⟩
  exact ⟨g.a,.inl rfl,h.other hg ne (.inl rfl),
    fun _ e out => e.resolve_right (fun f => out (f.symm ▸ b)),_,l b (.inr rfl),
    funext fun t => by rw [eq];simp [add,bit,Bool.xor_left_comm]⟩

theorem Setup.and_gate (hg : g ∈ n.G) (hg' : g.conj = true) :
    Gate (value r g.a) (value r g.b) (value r g.dst) := by
  obtain ⟨a,b,d,phase⟩ := Box.and_phases (h.act.sound _ hg) hg' (.inl rfl) (.inr rfl)
    (h.act.different _ hg)
  refine ⟨!a,!b,!d,fun t => ?_⟩
  unfold value
  rw [phase _ (r.valid _)]
  have hx (x y : Bool) : xor x y = !x ↔ y = true := by cases x <;> simp
  have hy (x y : Bool) : xor x y = true ↔ y = !x := by cases x <;> simp
  rw [hx,Bool.and_eq_true_iff,hy,hy]

theorem Setup.direct : ∃ b, Direct (value r N.dst) b := by
  obtain ⟨p,hp⟩ := r.read _ h.hi
  obtain ⟨b,hb⟩ := Box.blocked_value (h.act.sound _ h.gate) h.hand h.read
  obtain ⟨d,hd⟩ := hb
  refine ⟨xor p b,⟨d,fun t => ?_⟩,fun u z => passes r h.act h.hi h.label h.gate h.read h.once u z⟩
  apply hd
  refine ⟨r.valid _,?_⟩
  rw [hp,h.label]
  change xor p (xor p b) = b
  simp

theorem Setup.stable (rd : N.reads j) (ne : j ≠ i) :
    value r j (false,false,true,false) = value r j (false,true,true,false) :=
  h.sole.before h.act.chain h.act.sound (r.valid _) (r.valid _)
    (raw r h.hi h.label _ _ _ _ _) h.gate rd ne

theorem Setup.output (ht : T ∈ n.G) (hand : T.conj = true) (ans : T.dst = n.o) :
    Gate (value r T.a) (value r T.b) goal := by
  obtain ⟨a,b,c,ok⟩ := h.and_gate ht hand
  obtain ⟨p,hp⟩ := h.act.result.symm.phase
  obtain ⟨q,hq⟩ := r.out
  refine ⟨a,b,xor q (xor p c),fun t => ?_⟩
  rw [← ok t,ans]
  have eq : value r n.o t = xor p (xor q (goal t)) := by
    change wire n.v n.o (r.row (W t,W t,A t,B t,C t)) = _
    rw [hp _ (r.valid _),hq,diagonal]; rfl
  rw [eq]
  constructor
  · intro e;rw [e];simp
  intro e;rw [← e];simp

theorem Setup.final_ne (ht : T ∈ n.G) (hand : T.conj = true) (ans : T.dst = n.o) :
    T ≠ N := by
  intro eq
  subst T
  obtain ⟨p,hl,hr⟩ := (h.output ht hand ans).pins
  have pin : Pinned goal p (value r i) := h.read.elim (fun e => e.symm ▸ hl) (fun e => e.symm ▸ hr)
  obtain ⟨d,hd⟩ := pin
  obtain ⟨c,hc⟩ := r.read _ h.hi
  have val (x) : xor c x = d := by
    have e := hd (false,x,p,p) (by rw [same];simp)
    rw [value,hc,h.label] at e
    exact e
  have := Bool.xor_right_inj.mp ((val false).trans (val true).symm)
  contradiction

#print axioms Setup.direct

end KnuthNet.Restriction.Majority
