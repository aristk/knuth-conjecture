import KnuthConjecture.Network.FreeReachColumn

set_option autoImplicit false

/-! # Three deletions for a fictitious bit that can reach an AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

variable {E : Domain} {U V : List Nat} {w' : Values} {T' : Box}


theorem Runs.free_reach (h : Runs D s n) (hl : Live n.G n.o)
    (norm : Normal n.Y n.R n.P) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hd : n.d q = 2)
    (linear : ∀ g ∈ n.G, g.reads q → g.conj = false)
    (hf : FreeAt D s n.v (n.X.erase q) q) (hit : ReachesAnd D n.v n.X n.G q) :
    Drops D s n q 3 := by
  generalize he : n.Y.length = u
  induction u using Nat.strongRecOn generalizing n with
  | ind u ih =>
    by_cases hr : q ∈ n.R.flatten
    · obtain ⟨x,_,hx,_⟩ := show ReachesAnd D n.v n.X n.G q from hit
      obtain ⟨y,hy,_,eq,diff⟩ := hf _ hx
      obtain ⟨e,ey,ne⟩ := h.affected_column norm.distinct hr hx hy diff eq
      by_cases multiple : 2 ≤ n.R.flatten.count e
      · exact h.free_reach_column hl norm.distinct ho hq ey (norm.branch _ ey multiple)
          hf hx hy diff ne eq
      have := List.count_pos_iff.mpr (h.lin.square.det.mem ey)
      obtain ⟨m,hm,norm',_,mx,my,price,val',deg,hand,live⟩ :=
        h.expose_live norm ey (by omega)
      have mq : q ∈ m.X := mx.symm ▸ hq
      have val (i) (hi : i ∈ n.X) := val' _ (List.mem_append_left _ hi)
      have free : FreeAt D s m.v (m.X.erase q) q := by
        rw [mx]
        intro x hx
        obtain ⟨y,hy,es,agree,diff⟩ := hf _ hx
        refine ⟨y,hy,es,?_,?_⟩
        · intro i hi
          change m.port i x = m.port i y
          rw [val _ (List.mem_of_mem_erase hi)]
          exact agree _ hi
        change m.port q x ≠ m.port q y
        rw [val _ hq]
        exact diff
      have reach : ReachesAnd D m.v m.X m.G q := by
        obtain ⟨x,y,hx,hy,inlet,A,ha,ac,i,ai,ne⟩ := hit
        rw [mx]
        refine ⟨x,y,hx,hy,?_,A,(hand.mem ac).mpr ha,ac,i,ai,?_⟩
        · intro i hi hn
          change m.port i x = m.port i y
          rw [val _ hi]
          exact inlet _ hi hn
        have eq : m.port i = n.port i := by
          rcases ai with rfl | rfl
          · exact (hand.signals _ ha ac).1
          exact (hand.signals _ ha ac).2
        change m.port i x ≠ m.port i y
        rw [eq]
        exact ne
      have lin (g) (hg : g ∈ m.G) (gq : g.reads q) : g.conj = false :=
        Bool.eq_false_iff.mpr fun hc => Bool.false_ne_true
          ((linear _ ((hand.mem hc).mp hg) gq).symm.trans hc)
      have le : m.Y.length < u := by
        have := List.length_pos_of_mem ey
        rw [my,List.length_erase_of_mem ey];omega
      obtain ⟨l,run,eq,read,fee⟩ := ih _ le hm (live hl) norm' mq
        ((deg _ (List.mem_append_left _ mq)).trans hd) lin free reach rfl
      rw [mx] at eq
      unfold Net.price at price
      rw [mx] at price
      refine ⟨_,run,eq,?_,by omega⟩
      intro i hi x hx
      exact (read _ hi _ hx).trans (congrFun (val _ (List.mem_of_mem_erase (eq ▸ hi))) x)
    exact h.free_reach_port hl ho hq hd hr linear hf hit

#print axioms Runs.free_reach
end KnuthNet
