import KnuthConjecture.Network.EightCount

set_option autoImplicit false

/-! # Two gates must see a change, so at most three fixed XORs remain -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

namespace Bad

variable {σ : State145} {n : Net} {a : Nat → Nat} {w : Bits} {L R : List Nat}
  {b : Nat → Sig} {i j : Nat} {g : Box} (h : Bad σ n a w L R)

include h

omit h in
private theorem count_end {G : Program} {o : Nat} (none : ∀ g ∈ G, ¬g.reads o) :
    (refs G o).count o = 1 := by
  induction G with
  | nil => simp [refs]
  | cons g G ih =>
    obtain ⟨a,b⟩ := not_or.mp (none _ List.mem_cons_self)
    simp [refs,Ne.symm a,Ne.symm b,ih (fun _ m => none _ (List.mem_cons_of_mem _ m))]

theorem two_moving : 2 ≤ (n.G.filter (moving w)).length := by
  obtain ⟨g,T,rev⟩ := List.exists_cons_of_ne_nil (show n.G.reverse ≠ [] from fun k =>
    by have e := h.size;rw [List.reverse_eq_nil_iff.mp k] at e;contradiction)
  have tail : n.G = T.reverse ++ [g] := by simpa using congrArg List.reverse rev
  have ch : Chain n.X (T.reverse ++ [g]) n.o := tail ▸ h.chain
  obtain ⟨out,last⟩ := ch.last (tail ▸ h.basic.live)
  have one : (refs n.G n.o).count n.o = 1 :=
    count_end (by rw [tail,← out];exact last)
  have gm : g ∈ n.G := by simp [tail]
  let M := n.G.filter (moving w)
  have mg : g ∈ M := List.mem_filter.mpr ⟨gm,by simp [moving,out,h.result]⟩
  apply Nat.le_of_not_gt
  intro small
  have eq : M = [g] := by
    have pos := List.length_pos_of_mem mg
    obtain ⟨k,e⟩ := List.length_eq_one_iff.mp (by change M.length < 2 at small;omega : M.length = 1)
    rw [e] at mg
    rw [e,List.mem_singleton.mp mg]
  let V := n.X.filter w
  have sub : ∀ i ∈ refs n.G n.o, w i = true ↔ i ∈ n.o :: V := by
    intro i hi
    constructor
    · intro vi
      rcases List.mem_append.mp (h.chain.cover _ hi) with m|m
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m,vi⟩)
      obtain ⟨k,hk,rfl⟩ := mem_ids.mp m
      have q : k ∈ M := List.mem_filter.mpr ⟨hk,vi⟩
      rw [eq,List.mem_singleton] at q
      simp [q,out]
    intro m
    rcases List.mem_cons.mp m with rfl|u
    · exact h.result
    exact (List.mem_filter.mp u).2
  have nd : V.Nodup := h.fit.run.lin.inputs.filter _
  have fresh : n.o ∉ V := by
    intro e
    exact h.chain.sep (List.mem_filter.mp e).1 (mem_ids.mpr ⟨_,gm,out⟩)
  have cost := count_over_subset (List.nodup_cons.mpr ⟨fresh,nd⟩) (refs n.G n.o)
  rw [List.filter_congr (q := w) (fun i hi =>
    Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans (sub i hi).symm)),
    List.map_cons,List.sum_cons,one,count_over_subset nd,
    count_move _ h.result (fun _ m => (h.labels.gates _ m).1)] at cost
  have v : ((refs n.G n.o).filter (fun i => V.contains i)).length ≤ 4 := h.reads_bound
  have := List.length_pos_of_mem mg
  have := h.cancellations
  unfold M at *
  rw [eq,List.length_singleton] at cost
  omega

def usable (w : Bits) (g : Box) : Bool := !moving w g && !g.conj

theorem few : (n.G.filter (usable w)).length ≤ 3 := by
  have e := (List.filter_append_perm Box.conj n.G).length_eq
  have c := (List.filter_append_perm (moving w) (n.G.filter (fun t => !t.conj))).length_eq
  have eq : (n.G.filter (fun t => !t.conj)).filter (moving w) = n.G.filter (moving w) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro g hg
    by_cases hc : g.conj = true
    · obtain ⟨v,u⟩ := h.labels.gates g hg
      obtain ⟨x,y⟩ := u hc
      simp [moving,v,x,y]
    simp [hc]
  rw [List.length_append,eq,List.filter_filter] at c
  rw [List.length_append,h.size] at e
  have := h.ands
  have := h.two_moving
  unfold usable
  omega

end Bad

end KnuthNet.Eight
