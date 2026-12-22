import KnuthConjecture.Network.MajorityCut

set_option autoImplicit false

/-! # A changing AND reaches the answer directly or through one XOR -/

namespace KnuthNet.Restriction.Majority

open KnuthMatrix KnuthChart

open Block TableSearch

variable {D : Domain} {s : Sig} {n : Net} {i j k : Nat} {N M T g : Box}
    {r : Model D s n.v n.X (Block.neg false) quint}

variable (h : Setup n r i N)
include h

theorem Setup.short {L : Program} (eq : n.G = L ++ [T])
    (ands : ∀ t ∈ L, t.conj = true → t = N ∨ t = M)
    (mem : M ∈ L) (ans : T.dst = n.o)
    (moves : value r M.dst (false,false,true,false) ≠ value r M.dst (false,true,true,false)) :
    ∃ j, T.reads j ∧ ∃ f, Literal f ∧ value r j = add (value r M.dst) f := by
  have hm : M ∈ n.G := by rw [eq];exact List.mem_append_left _ mem
  have ht : T ∈ n.G := by rw [eq];simp
  have ne : M.dst ≠ n.o := by
    intro e
    have nd := h.distinct
    rw [eq] at nd
    exact (List.nodup_append.mp nd).2.2 _ mem _ List.mem_cons_self
      (h.act.chain.same_gate hm ht (e.trans ans.symm))
  have final {t j} (mt : t ∈ n.G) (hand : t.conj = true) (read : t.reads j)
      (source : j ∈ ids n.G) (nm : ¬M.reads j) (move : value r j (false,false,true,false) ≠
        value r j (false,true,true,false)) : T.reads j := by
    rw [eq] at mt
    rcases List.mem_append.mp mt with ml|ml
    · rcases ands _ ml hand with rfl|rfl
      · exact (move (h.stable read (fun e => h.act.chain.sep h.hi (e ▸ source)))).elim
      exact (nm read).elim
    exact (List.mem_singleton.mp ml) ▸ read
  obtain ⟨g,hg,read⟩ := (of_ref (h.act.live _ hm)).resolve_left ne
  have src : M.dst ∈ ids n.G := mem_ids.mpr ⟨_,hm,rfl⟩
  by_cases and : g.conj = true
  · have rd := final hg and read src (h.act.chain.no_loop hm) moves
    exact ⟨_,rd,bit false,⟨false,bit false,.inr (.inr (.inr rfl)),rfl⟩,
      by funext t;simp [add,bit]⟩
  have ex := Bool.eq_false_iff.mpr and
  obtain ⟨k,_,_,one,f,lit,ef⟩ := h.step hg ex
  have out : M.dst ∉ n.X := fun e => h.act.chain.sep e src
  rw [← one _ read out] at ef
  obtain ⟨t,mt,hand,rd⟩ := (h.layout g hg ex).2
  have change : value r g.dst (false,false,true,false) ≠ value r g.dst (false,true,true,false) := by
    rw [ef,add,add,lit.lin.still false false true true false]
    exact fun e => moves (Bool.xor_left_inj.mp e)
  have last := final mt hand rd (mem_ids.mpr ⟨_,hg,rfl⟩)
    (h.act.chain.no_cycle hm hg read) change
  exact ⟨_,last,_,lit,ef⟩

end KnuthNet.Restriction.Majority
