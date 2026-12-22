import KnuthConjecture.Network.SpareRow

set_option autoImplicit false

/-! # The ordinary program on the blocking face of an auxiliary -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


/-- The gate g and possibly its unused partner have been removed.
Every other gate is either kept or transmits its unmarked input. -/
structure Stop (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) : Prop
    extends AuxFace σ n a q t p where
  pack : Packed n
  cut : τ = cut11 σ t p b
  face : FullFace σ τ t b
  gate : g ∈ n.G
  conj : g.conj = true
  arg : g.reads q
  fixedG : Fixed τ.Dom (n.port g.dst)
  single : (refs n.G n.o).count g.dst ≤ 1
  subG : H ⊆ n.G
  gone : g ∉ H
  earlier : ∀ A ∈ n.G, A ∉ H → A = g ∨ g.reads A.dst
  chain : Chain (g.dst :: n.U) H n.o
  run : Runs τ.Dom (target τ) m
  inputs : m.X ⊆ n.X
  value' : m.v = n.v
  prog : m.G = rewrite f H
  out : f n.o = some m.o
  action : Action f H
  marks : ∀ l ∈ refs H n.o, f l = none → l = q ∨ l = g.dst
  marked : f g.dst = none
  kept : ∀ A ∈ H, f A.dst ≠ none
  arrives : Arrives f (KnuthNet.ports n.U H n.o) m.U
  routed : ∀ l ∈ refs H n.o, ∀ i, f l = some i → Same τ.Dom (n.port l) (n.port i)

def Spare (σ : State145) (n : Net) (q : Nat) (H : Program) (f : Wiring) (i : Nat) : Prop :=
  (∃ e, Adjustable σ n q e ∧ f e = some i) ∨ (∃ A ∈ H, A.reads q ∧ f A.dst = some i)

structure Inlet (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring)
    (u i j : Nat) (A B : Box) (e : Nat) : Prop extends Stop σ τ n a q t p b g H m f where
  mounted : Mounted τ m a u i j
  old : A ∈ H
  new : B ∈ m.G
  andB : B.conj = true
  image : A.image f = some B
  ae : A.reads e
  ei : f e = some i
  bj : B.reads j

namespace Stop
variable (h : Stop σ τ n a q t p b g H m f)
include h

theorem qp : q ∈ n.P :=
  mem_ports.mpr ⟨h.arg.refs h.gate _,List.mem_append_right _ h.aux⟩

theorem qcount : (refs n.G n.o).count q ≤ 2 := by
  rw [← count_ports (List.mem_append_right n.X h.aux)]
  exact h.two_ports h.pack h.aux

theorem sole (ha : A ∈ H) (hr : A.reads g.dst) : Sole n.G n.o g.dst A :=
  sole_of_count (h.subG ha) hr (by
    have := List.count_pos_iff.mpr (hr.refs (h.subG ha) n.o)
    have := h.single
    omega)

theorem second (ha : A ∈ H) (hr : A.reads q) :
    n.P.count q = 2 ∧ ∀ B ∈ H, B.reads q → B = A := by
  have he : A ≠ g := fun e => h.gone (e ▸ ha)
  have hc : (refs (n.G.erase g) n.o).count q = 1 := by
    have := List.count_pos_iff.mpr (hr.refs ((List.mem_erase_of_ne he).mpr (h.subG ha)) n.o)
    have hd := h.qcount
    rw [(refs_perm (List.perm_cons_erase h.gate) _).count_eq,refs,List.count_cons,List.count_cons] at hd
    rcases h.arg with eq | eq <;> simp only [← eq,beq_self_eq_true,ite_true] at hd <;> omega
  refine ⟨?_,fun B hb hbq => (sole_of_count ((List.mem_erase_of_ne he).mpr (h.subG ha))
    hr hc).only B ((List.mem_erase_of_ne (show B ≠ g from fun eq => h.gone (eq ▸ hb))).mpr
      (h.subG hb)) hbq⟩
  have hd := h.qcount
  rw [Net.P,Net.U,count_ports (List.mem_append_right n.X h.aux)]
  apply Nat.le_antisymm hd
  rw [(refs_perm (List.perm_cons_erase h.gate) _).count_eq,refs,List.count_cons,List.count_cons]
  rcases h.arg with eq | eq <;> simp only [← eq,beq_self_eq_true,ite_true] <;> omega

theorem one_extra (hi : Spare σ n q H f i) (hj : Spare σ n q H f j) : i = j := by
  rcases hi with ⟨e,he,ei⟩ | ⟨A,ha,aq,ai⟩ <;> rcases hj with ⟨c,hc,cj⟩ | ⟨B,hb,bq,bj⟩
  · rw [(h.single_adjustment h.pack h.aux h.qp he).2 hc] at ei
    exact Option.some.inj (ei.symm.trans cj)
  · have := (h.single_adjustment h.pack h.aux h.qp he).1
    have := (h.second hb bq).1
    omega
  · have := (h.single_adjustment h.pack h.aux h.qp hc).1
    have := (h.second ha aq).1
    omega
  rw [(h.second hb bq).2 _ ha aq] at ai
  exact Option.some.inj (ai.symm.trans bj)

end Stop
end KnuthNet
