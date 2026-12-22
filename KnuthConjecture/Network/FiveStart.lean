import KnuthConjecture.Network.FivePorts

set_option autoImplicit false

/-! # The first AND has two private bottom XORs as operands -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {b : Nat → Sig}
  {p q g : Box} {i j : Nat} {H : Program} {U : List Nat}

structure BottomXor (n : Net) (p : Box) : Prop where
  mem : p ∈ n.G
  left : p.a ∈ n.X
  right : p.b ∈ n.X
  gate : p.conj = false

theorem BottomXor.input (hp : BottomXor n p) (hr : p.reads i) : i ∈ n.X :=
  hr.mem hp.left hp.right

structure FirstProduct (n : Net) (g p q : Box) : Prop where
  mem : g ∈ n.G
  gate : g.conj = true
  fst : BottomXor n p
  snd : BottomXor n q
  left : g.reads p.dst
  right : g.reads q.dst
  ne : p.dst ≠ q.dst
  sole : Sole n.G n.o p.dst g
  other : Sole n.G n.o q.dst g

theorem FirstProduct.swap (d : FirstProduct n g p q) : FirstProduct n g q p :=
  ⟨d.mem,d.gate,d.snd,d.fst,d.right,d.left,d.ne.symm,d.other,d.sole⟩

namespace FiveGates

variable (h : FiveGates σ n a b)
include h

theorem first_aux (hc : Chain U H n.o) (sub : H ⊆ n.G)
    (some : ∃ t ∈ H, t.conj = true)
    (avail : ∀ i ∈ U, i ∈ n.X ∨ ∃ p, BottomXor n p ∧ p.dst = i) :
    ∃ g p q, FirstProduct n g p q := by
  induction H generalizing U with
  | nil => simp at some
  | cons g H ih =>
    have hg := sub List.mem_cons_self
    cases e : g.conj with
    | false =>
      have prim (t) (ht : t ∈ U) (hr : g.reads t) : t ∈ n.X := by
        rcases avail t ht with hx | ⟨p,hp,rfl⟩
        · exact hx
        have := h.and_reader hp.left hp.right hp.mem hp.gate hg hr
        exact (Bool.false_ne_true (e.symm.trans this)).elim
      have bot : BottomXor n g :=
        ⟨hg,prim _ hc.1 (.inl rfl),prim _ hc.2.1 (.inr rfl),e⟩
      obtain ⟨t,ht,he⟩ := some
      refine ih hc.2.2.2 (fun _ hm => sub (List.mem_cons_of_mem _ hm)) ⟨t,?_,he⟩ ?_
      · exact (List.mem_cons.mp ht).resolve_left (fun eq => by rw [eq,e] at he;contradiction)
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact .inr ⟨g,bot,rfl⟩
      exact avail _ hi
    | true =>
      have bot (t) (ht : t ∈ U) (hr : g.reads t) : ∃ p, BottomXor n p ∧ p.dst = t :=
        (avail t ht).resolve_left (fun hx => h.no _ hx ⟨_,hg,e,hr⟩)
      obtain ⟨p,hp,ea⟩ := bot _ hc.1 (.inl rfl)
      obtain ⟨q,hq,eb⟩ := bot _ hc.2.1 (.inr rfl)
      have ne : p.dst ≠ q.dst := by rw [ea,eb];exact h.diff hg
      exact ⟨g,p,q,hg,e,hp,hq,.inl ea,.inr eb,ne,
        h.private_pair hp.left hp.right hp.mem hp.gate hq.left hq.right hq.mem hg
          (.inl ea) (.inr eb) ne,
        h.private_pair hq.left hq.right hq.mem hq.gate hp.left hp.right hp.mem hg
          (.inr eb) (.inl ea) ne.symm⟩

theorem first : ∃ g p q, FirstProduct n g p q := by
  obtain ⟨g,hg⟩ := List.exists_mem_of_length_pos
    (show 0 < (n.G.filter Box.conj).length by rw [h.ands];decide)
  exact h.first_aux h.masks.chain (List.Subset.refl n.G)
    ⟨_,List.mem_filter.mp hg⟩ (fun _ h => .inl h)

#print axioms first

end FiveGates

end KnuthNet
