import KnuthConjecture.Network.Enclosed

set_option autoImplicit false

/-! # The wires inside a projected triangle -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

def inside (f : Wiring) (q i j l : Nat) : Prop :=
  l = q ∨ f l = some i ∨ f l = some j

def absorbed (n : Net) (f : Wiring) (g : Box) (i j : Nat) : Prop :=
  ∃ A ∈ n.G, A.reads g.dst ∧ (f A.dst = some i ∨ f A.dst = some j)

theorem GateFeed.absorb (h : GateFeed n f g.dst i x) (j : Nat) : absorbed n f g i j := by
  obtain ⟨A,ha,rfl,hr,_⟩ := h.gate
  exact ⟨_,ha,hr,.inl h.out⟩

theorem absorbed.swap (h : absorbed n f g i j) : absorbed n f g j i := by
  obtain ⟨A,ha,hr,he⟩ := h
  exact ⟨_,ha,hr,he.symm⟩

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem left_input (hc : C ∈ n.G) (cl : C.reads l) (el : f l = some i) :
    C = g ∨ C = t ∨ f C.dst = some i := by
  rcases h.reader hc cl el with e | e | hs | hs
  · exact .inl e
  · exact .inr (.inl e.1)
  · exact .inr (.inr hs.out)
  exact .inr (.inr hs.out)

theorem second_use (hs : StartFeed n f q i c) :
    q ≠ n.o ∧ (∀ C ∈ n.G, C.reads q → C ≠ g → f C.dst = some i) ∧
    ∀ L ∈ n.R, q ∈ L → L.Perm [q,c,i] ∧ f c = some i := by
  have hud := List.mem_append_left n.Y h.prim.input
  rcases hs with hs | ⟨R,hr,er⟩
  · obtain ⟨t,ht,eq,tq,_⟩ := hs.gate
    subst c
    have ne : g ≠ t := fun e => by have := hs.out; rw [← e,h.fix] at this;contradiction
    obtain ⟨no,out,only⟩ := Net.two_uses h.gate h.arg ht tq ne hud (Nat.le_of_eq h.twice)
    refine ⟨out,fun C hc cq ng => ?_,fun L hl ql => (no (List.mem_flatten.mpr ⟨_,hl,ql⟩)).elim⟩
    rw [(only _ hc cq).resolve_left ng]
    exact hs.out
  have qr := er.mem_iff.mpr (by simp : q ∈ [q,c,i])
  have hd := h.twice
  rw [n.degree hud] at hd
  have := List.count_pos_iff.mpr (h.arg.refs h.gate n.o)
  have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,hr,qr⟩ : q ∈ n.R.flatten)
  have so := sole_of_count h.gate h.arg (o := n.o) (by omega)
  refine ⟨so.out,fun _ hc cq ng => (ng (so.only _ hc cq)).elim,?_⟩
  intro L hl ql
  have eq : L = R := by
    apply Classical.byContradiction
    intro ne
    rw [(List.perm_cons_erase hr).flatten.count_eq,List.flatten_cons,List.count_append] at hd
    have := List.count_pos_iff.mpr qr
    have := List.count_pos_iff.mpr (List.mem_flatten.mpr
      ⟨_,(List.mem_erase_of_ne ne).mpr hl,ql⟩ : q ∈ (n.R.erase R).flatten)
    omega
  exact ⟨eq ▸ er,h.trace.on_pair h.fit.run.lin h.basic hr er (h.inputs ▸ h.triangle.left)⟩

theorem within_rows (hs : StartFeed n f q i c) (L) (hl : L ∈ n.R) (e) (he : e ∈ L)
    (pe : inside f q i j e) : ∀ l ∈ L, inside f q i j l := by
  have ql : q ∈ L := by
    rcases pe with rfl | ei | ej
    · exact he
    · exact (h.trace.lost_row h.fit.run.lin h.basic h.sole.1 hl he ei).2
    exact (h.trace.lost_row h.fit.run.lin h.basic h.swap.sole.1 hl he ej).2
  obtain ⟨perm,fc⟩ := (h.second_use hs).2.2 _ hl ql
  intro l mem
  have := perm.mem_iff.mp mem
  simp at this
  rcases this with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl fc)
  exact .inr (.inl h.ident)

theorem exterior (hv : σ.Dom v) (hz : σ.Dom z)
    (he : ∀ l ∈ σ.Re, l ∉ [u,a i,a j,a q] → v l = z l)
    (l) (hl : l ∈ n.X) (hn : ¬inside f q i j l) : n.v v l = n.v z l := by
  have inj {r} (hr : r ∈ n.X) := h.reads.injective h.opt h.varies hl hr
  apply (h.reads _ hl).2.agree hv hz
  apply he _ (real_of_mem h.inst (h.reads _ hl).1)
  intro hit
  simp at hit
  rcases hit with e | e | e | e
  · exact h.unread h.triangle (List.mem_map.mpr ⟨_,hl,e⟩)
  · exact hn (.inr (.inl (inj h.old_left e ▸ h.ident)))
  · exact hn (.inr (.inr (inj h.swap.old_left e ▸ h.swap.ident)))
  exact hn (.inl (inj h.prim.input e))

end Splice
end KnuthNet
