import KnuthConjecture.Network.Fan

set_option autoImplicit false

/-! # The two possible pairs at the output AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {J : Program} {u v m w g k b : Box} {i j : Nat}
  {σ : State145} {n : Net} {a : Nat → Nat}

private theorem direct_count (J : Program) (i o : Nat)
    (h : ∀ g ∈ J, g.conj = true → g.reads i) :
    (J.filter Box.conj).length ≤ (refs J o).count i := by
  induction J with
  | nil => simp
  | cons g J ih =>
    have hh := ih (fun _ hg => h _ (List.mem_cons_of_mem _ hg))
    simp only [refs,List.filter_cons,List.count_cons,beq_iff_eq]
    split
    · rename_i e
      rw [List.length_cons]
      rcases h g List.mem_cons_self e with he | he <;>
        simp only [he.symm,ite_true] <;> omega
    omega

namespace Fan

variable (h : Fan σ n a u v m w J b)
include h

theorem two : (J.filter Box.conj).length ≤ 2 := by
  have hh := direct_count J b.dst n.o (fun g hg hc =>
    h.partnerB hg hc ▸ (h.signal hg).2.2.1)
  have he := excess_at (P := refs n.G n.o) (d := 1) (List.mem_filter.mp h.forked).1
  rw [h.counts.2.1,h.shape] at he
  have sub : (refs J n.o).count b.dst ≤ (refs (J ++ [w]) n.o).count b.dst := by
    suffices ∀ K, (refs K n.o).count b.dst ≤ (refs (K ++ [w]) n.o).count b.dst from this J
    intro K
    induction K with
    | nil => simp [refs,List.count_cons];omega
    | cons g K ih =>
      simp only [List.cons_append,refs,List.count_cons]
      omega
  simp only [refs,List.count_cons] at he
  omega

theorem cover_final (P : List Nat) (hc : ∀ g, FinalXor J b g → g.dst ∈ P) :
    σ.Fp.length ≤ (J.filter Box.conj).length + P.length + 3 ∧
    (b = m → σ.Fp.length ≤ (J.filter Box.conj).length + P.length + 2) := by
  let L := ids (J.filter Box.conj) ++ P
  have hx (i) (hi : i ∈ ids J) : i = b.dst ∨ i ∈ L := by
    obtain ⟨g,hg,rfl⟩ := mem_ids.mp hi
    by_cases hn : g.dst = b.dst
    · exact .inl hn
    cases he : g.conj
    · exact .inr (List.mem_append_right _ (hc _ ⟨hg,he,hn⟩))
    exact .inr (List.mem_append_left _ (mem_ids.mpr ⟨_,List.mem_filter.mpr ⟨hg,he⟩,rfl⟩))
  have hl := h.length
  have hs : L.length = (J.filter Box.conj).length + P.length := by simp [L,ids]
  have hid : (ids J).length = J.length := List.length_map _
  constructor
  · have := nodup_length_le145 _ (b.dst :: L) h.names.1 (fun _ e => List.mem_cons.mpr (hx _ e))
    rw [List.length_cons] at this
    omega
  intro e
  have := nodup_length_le145 _ L h.names.1 (fun i hi =>
    (hx i hi).resolve_left (fun hn => h.names.2.1 ((hn.trans (congrArg Box.dst e)) ▸ hi)))
  omega

theorem both (hg : FinalXor J b g) (hk : FinalXor J b k) (hne : g.dst ≠ k.dst) :
    (w.a = g.dst ∧ w.b = k.dst) ∨ (w.b = g.dst ∧ w.a = k.dst) := by
  rcases h.final hg with ha | ha <;> rcases h.final hk with hb | hb
  · exact (hne (ha.trans hb.symm)).elim
  · exact .inl ⟨ha.symm,hb.symm⟩
  · exact .inr ⟨ha.symm,hb.symm⟩
  exact (hne (ha.trans hb.symm)).elim

theorem double : ∃ g k, FinalXor J b g ∧ FinalXor J b k ∧ g.dst ≠ k.dst ∧
    (σ.Fp.length = 6 ∨ (b ∈ J ∧ ∃ x ∈ J, x.conj = true ∧ prev n g = x.dst)) ∨
    FinalXor J b g ∧ k ∈ J ∧ k.conj = true ∧ w.reads k.dst ∧ b ∈ J ∧
      ∃ x ∈ J, x.conj = true ∧ x.dst ≠ k.dst := by
  have ht := h.two
  have hf := h.six
  have hq := h.counts.2.2.1
  obtain ⟨g,hg⟩ : ∃ g, FinalXor J b g := by
    apply Classical.byContradiction
    intro hn
    have := (h.cover_final [] (fun g hg => (hn ⟨g,hg⟩).elim)).1
    rw [List.length_nil] at this
    omega
  by_cases hh : ∃ k, FinalXor J b k ∧ g.dst ≠ k.dst
  · obtain ⟨k,hk,hne⟩ := hh
    by_cases hd : σ.Fp.length = 6
    · exact ⟨_,_,.inl ⟨hg,hk,hne,.inl hd⟩⟩
    have hb : b ∈ J := by
      rcases h.origin with he | he
      · have := (h.cover_final [w.a,w.b] (fun g hh => by
          simpa [Box.reads] using h.final hh)).2 he
        simp at this
        omega
      exact he.1
    obtain ⟨x,hx,hx'⟩ := h.direct
    obtain ⟨r,hr,hp⟩ : ∃ r, FinalXor J b r ∧ prev n r = x.dst := by
      rcases h.path hx hx' with e | e
      · have neq (s) (hs : FinalXor J b s) : x.dst ≠ s.dst := fun he =>
          Bool.false_ne_true (hs.2.1.symm.trans ((h.chain.same_gate (h.sub hx)
            (h.sub hs.1) he) ▸ hx'))
        rcases h.both hg hk hne with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
          simp [Box.reads,ha,hb,neq _ hg,neq _ hk] at e
      exact e
    by_cases he : r.dst = g.dst
    · exact ⟨_,_,.inl ⟨hr,hk,he.symm ▸ hne,.inr ⟨hb,x,hx,hx',hp⟩⟩⟩
    exact ⟨_,_,.inl ⟨hr,hg,he,.inr ⟨hb,x,hx,hx',hp⟩⟩⟩
  have only (k) (hk : FinalXor J b k) : k = g :=
    h.chain.same_gate (h.sub hk.1) (h.sub hg.1) (Classical.byContradiction fun e =>
      hh ⟨k,hk,Ne.symm e⟩)
  have hd := h.cover_final [g.dst] (fun k hk => by rw [only k hk]; simp)
  simp only [List.length_cons,List.length_nil] at hd
  have hb : b ∈ J := (h.origin.resolve_left (by intro he;have := hd.2 he;omega)).1
  have hlen : (J.filter Box.conj).length = 2 := by omega
  have pick (i : Nat) : ∃ k ∈ J, k.conj = true ∧ k.dst ≠ i := by
    apply Classical.byContradiction
    intro hn
    have nd : (ids (J.filter Box.conj)).Nodup :=
      h.names.1.sublist (List.filter_sublist.map Box.dst)
    have hl := nodup_length_le145 _ [i] nd (by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_ids.mp hj
      obtain ⟨hk,he⟩ := List.mem_filter.mp hk
      exact List.mem_singleton.mpr (Classical.byContradiction fun e => hn ⟨_,hk,he,e⟩))
    simp [ids,hlen] at hl
  obtain ⟨k,hk,hk',hne⟩ := pick (prev n g)
  have hr := (h.path hk hk').resolve_right (by
    rintro ⟨r,hr,he⟩
    rw [only r hr] at he
    exact hne he.symm)
  exact ⟨_,_,.inr ⟨hg,hk,hk',hr,hb,pick k.dst⟩⟩

#print axioms double

end Fan
end KnuthNet
