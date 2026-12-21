import KnuthConjecture.Network.ConditionalLabels

set_option autoImplicit false

/-! # At most one input changes its route when the conditional gate is fixed -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {η : State145} {f : Wiring} {g A B C : Box} {u w c d e : Nat} {s : Row} {K : Rows} {W : List Nat}

variable {l v w' : Nat} {T J : Box}

def Passed (n : Net) (f : Wiring) (g T : Box) (l : Nat) : Prop :=
  T ∈ n.G.erase g ∧ T.reads g.dst ∧ f T.dst = some l

namespace ConditionalTrace
variable (h : ConditionalTrace σ ρ n a W u i j q e d g r s K m k f)
include h

local notation "N" => n.condTail i j e d g K

theorem mark : f g.dst = none :=
  (h.trace.marks _ (List.mem_append_left _ List.mem_cons_self)).mpr List.mem_cons_self

theorem origin (ha : A ∈ k.G) : ∃ B ∈ n.G.erase g, B.image f = some A :=
  List.mem_filterMap.mp (h.gates ▸ ha : A ∈ rewrite f (n.G.erase g))

theorem initial (hl : l ∈ (N).U) (ne : l ≠ g.dst) : f l = some l := by
  obtain ⟨d,hd,he⟩ := h.trace.reduction
  rw [he _ hl (by simp [ne])]
  apply congrArg
  apply Eq.symm
  apply hd.closed (fun t => l = t) _ _ rfl
  intro L hL len
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hL
  rw [h.width _ hs] at len
  have := h.tail_run.wide _ hs
  omega

theorem relay (hl : l ∈ refs (n.G.erase g) n.o) (he : f l = some v) (ne : l ≠ v) :
    ∃ T, Passed n f g T v ∧ l = T.dst := by
  rcases List.mem_append.mp (h.tail_run.chain.cover _ hl) with hm | hm
  · have hn : l ≠ g.dst := fun e => by rw [e,h.mark] at he; contradiction
    exact (ne (Option.some.inj ((h.initial hm hn).symm.trans he))).elim
  obtain ⟨T,ht,rfl⟩ := mem_ids.mp hm
  refine ⟨T,⟨ht,?_,he⟩,rfl⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,ea,eb,_⟩ := h.trace.image h.tail_run.chain h.distinct_gate h.zero ht no
  have hh := h.trace.action _ ht
  simp only [Box.step,ea,eb] at hh
  exact ne (Option.some.inj (hh.symm.trans he))

theorem unique (hp : Passed n f g T c) (hp' : Passed n f g J l) : T = J ∧ c = l := by
  have he := (sole_of_count hp.1 hp.2.1 h.count).only _ hp'.1 hp'.2.1
  subst J
  exact ⟨rfl,Option.some.inj (hp.2.2.symm.trans hp'.2.2)⟩

theorem unshifted (hn : ¬∃ T, Passed n f g T c) (hl : l ∈ refs (n.G.erase g) n.o)
    (he : f l = some c) : l = c := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨T,ht,_⟩ := h.relay hl he ne
  exact hn ⟨_,ht⟩

theorem private_of_old (hc : c ∈ k.X) (hd : n.d c = 1) (hn : ¬∃ T, Passed n f g T c) :
    k.d c ≤ 1 := by
  have hm := h.trace.count c (h.glue.inputs ▸ hc) (by
    intro l hl he
    have ne : l ≠ g.dst := fun e => by rw [e,h.mark] at he;contradiction
    exact Option.some.inj ((h.initial hl ne).symm.trans he))
  change m.R.flatten.count c ≤ K.flatten.count c at hm
  have he := count_rewrite (G := n.G.erase g) h.output (fun _ => h.unshifted hn)
  have uk : c ∈ k.U := List.mem_append_left _ hc
  rw [← h.gates] at he
  rw [k.degree uk,h.glue.count _ uk]
  rw [n.degree (List.mem_append_left _ (h.mem hc).1),h.pair.perm.flatten.count_eq,
    List.flatten_cons,List.flatten_cons,List.count_append,List.count_append,
    (refs_perm (List.perm_cons_erase h.pair.gate.gate) _).count_eq,refs,
    List.count_cons,List.count_cons] at hd
  omega

theorem force (hb : Balanced σ) (hc : c ∈ k.X) (hd : k.d c = 2)
    (ha : A ∈ k.G) (ac : A.conj = true) (ar : A.reads c) : ∃ T, Passed n f g T c := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨B,hB,im⟩ := h.origin ha
  obtain ⟨l,bl,el⟩ := Box.reads.preimage im ar
  have eq := h.unshifted hn (bl.refs hB _) el
  have := (h.ports hb B (List.mem_of_mem_erase hB) ((Box.of_image im).2.2.2.trans ac)
    c (h.mem hc).1 (eq ▸ bl)).1
  have := h.private_of_old hc this hn
  omega

theorem one_of_pair (hb : Balanced σ) (hc : c ∈ k.X) (hl : l ∈ k.X) (ne : c ≠ l)
    (ha : A ∈ k.G) (ac : A.conj = true) (ar : A.reads c) (al : A.reads l) :
    (∃ T, Passed n f g T c) ∨ (∃ T, Passed n f g T l) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨B,hB,im⟩ := h.origin ha
  have old {x} (hr : A.reads x) (hn : ¬∃ T, Passed n f g T x) : B.reads x := by
    obtain ⟨s,bs,es⟩ := Box.reads.preimage im hr
    exact h.unshifted hn (bs.refs hB _) es ▸ bs
  exact ne ((h.ports hb B (List.mem_of_mem_erase hB) ((Box.of_image im).2.2.2.trans ac)
    _ (h.mem hl).1 (old al (not_or.mp no).2)).2 _ (h.mem hc).1 (old ar (not_or.mp no).1))

end ConditionalTrace
#print axioms ConditionalTrace.force
end KnuthNet
