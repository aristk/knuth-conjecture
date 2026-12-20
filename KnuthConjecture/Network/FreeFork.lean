import KnuthConjecture.Network.ForkMarks

set_option autoImplicit false

/-! # A freely variable pair at a branching XOR -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {U M : List Nat} {G : Program} {o : Nat} {D : Domain} {v : Values}

theorem Chain.first_change (h : Chain U G o) (hs : Sound D v G)
    (hu : M ⊆ U) (hp : Apart M G) (hl : ∀ g ∈ G, g.a ∈ M ∨ g.b ∈ M → g.conj = false)
    (ho : o ∉ M) (he : ∃ i ∈ M, i ∈ refs G o) :
    ∃ k ∈ G, (k.a ∈ M ∨ k.b ∈ M) ∧
      ∀ x, D x → ∀ y, D y → (∀ i ∈ U, v x i ≠ v y i ↔ i ∈ M) → v x k.dst ≠ v y k.dst := by
  induction G generalizing U with
  | nil =>
    obtain ⟨i,hi,he⟩ := he
    exact (ho ((List.mem_singleton.mp he) ▸ hi)).elim
  | cons g G ih =>
    by_cases hm : g.a ∈ M ∨ g.b ∈ M
    · refine ⟨g,List.mem_cons_self,hm,?_⟩
      intro x hx y hy hc
      have hh := hs.head
      unfold Box.ok at hh
      rw [hl _ List.mem_cons_self hm] at hh
      intro he
      have eq := Same.agree (Same.symm hh) hx hy he
      change xor (v x g.a) (v x g.b) = xor (v y g.a) (v y g.b) at eq
      have ha := hc _ h.1
      have hb := hc _ h.2.1
      have hn := hp _ List.mem_cons_self
      rcases hm with hm | hm
      · have := Classical.byContradiction fun e => hn hm (hb.mp e)
        rw [this] at eq
        exact ha.mpr hm (Bool.xor_left_inj.mp eq)
      have := Classical.byContradiction fun e => hn (ha.mp e) hm
      rw [this] at eq
      exact hb.mpr hm (Bool.xor_right_inj.mp eq)
    obtain ⟨i,hi,he⟩ := he
    have hu' : i ∈ refs G o := by
      rcases List.mem_cons.mp he with e | he
      · exact (hm (.inl (e ▸ hi))).elim
      exact (List.mem_cons.mp he).resolve_left (fun e => hm (.inr (e ▸ hi)))
    obtain ⟨k,hk,hk',hh⟩ := ih h.2.2.2 hs.tail (fun _ e => List.mem_cons_of_mem _ (hu e))
      (fun _ e => hp _ (List.mem_cons_of_mem _ e)) (fun _ e => hl _ (List.mem_cons_of_mem _ e))
      ⟨_,hi,hu'⟩
    refine ⟨k,List.mem_cons_of_mem _ hk,hk',?_⟩
    intro x hx y hy hc
    apply hh x hx y hy
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · have eq (j) (hj : j ∈ U) (hn : j ∉ M) : v x j = v y j :=
        Classical.byContradiction fun e => hn ((hc _ hj).mp e)
      obtain ⟨f,hm'⟩ := Box.table hs.head
      have he : v x g.dst = v y g.dst := hm'.agree hx hy (by
        rw [eq _ h.1 (not_or.mp hm).1,eq _ h.2.1 (not_or.mp hm).2])
      exact ⟨fun ne => (ne he).elim,fun e => (h.2.2.1 (hu e)).elim⟩
    exact hc _ hj

namespace Fork

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {g : Box} {p : Nat} {b : Bool}

theorem change_gate (h : Fork σ n a g G p)
    (hr : (refs G n.o).count g.a + (refs G n.o).count g.b = 1) :
    ∃ k ∈ G, (∀ s ∈ G, s.a ∈ [g.a,g.b] ∨ s.b ∈ [g.a,g.b] → s = k) ∧
      ∀ x, σ.Dom x → ∀ y, σ.Dom y →
        (∀ i ∈ g.dst :: n.X, n.v x i ≠ n.v y i ↔ i ∈ [g.a,g.b]) → n.v x k.dst ≠ n.v y k.dst := by
  let L := [g.a,g.b]
  have sub : L ⊆ n.X := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.left
    exact (List.mem_singleton.mp hi).symm ▸ h.right
  have hn : n.o ∉ L := fun e => h.reads.no_output h.opt.run h.inst (by have := h.big; omega) (sub e)
  have he : ∃ i ∈ L, i ∈ refs G n.o := by
    by_cases hc : 0 < (refs G n.o).count g.a
    · exact ⟨g.a,by simp [L],List.count_pos_iff.mp hc⟩
    exact ⟨g.b,by simp [L],List.count_pos_iff.mp (by omega)⟩
  have ap : Apart L G := fun _ hk e e' =>
    h.apart _ hk (List.mem_cons_of_mem _ e) (List.mem_cons_of_mem _ e')
  obtain ⟨k,hk,huse,hh⟩ := h.tail.first_change h.suffix (fun _ e => List.mem_cons_of_mem _ (sub e))
    ap (by
      intro k hk he
      apply h.uses_linear hk
      simp only [L,List.mem_cons,List.not_mem_nil,or_false] at he
      grind) hn he
  refine ⟨_,hk,?_,hh⟩
  have reads (s : Box) (hs : s ∈ G) (he : s.a ∈ L ∨ s.b ∈ L) :
      s.reads g.a ∧ 0 < (refs G n.o).count g.a ∨ s.reads g.b ∧ 0 < (refs G n.o).count g.b := by
    have dec (i) (hi : s.reads i) : 0 < (refs G n.o).count i := List.count_pos_iff.mpr
      (hi.elim (fun e => e.symm ▸ (box_refs hs n.o).1) (fun e => e.symm ▸ (box_refs hs n.o).2))
    have hu : s.reads g.a ∨ s.reads g.b := by
      simp only [L,List.mem_cons,List.not_mem_nil,or_false] at he
      unfold Box.reads
      grind
    exact hu.imp (fun e => ⟨e,dec _ e⟩) (fun e => ⟨e,dec _ e⟩)
  intro s hs he
  rcases reads _ hk huse with ⟨ha,hc⟩ | ⟨hb,hc⟩
  · exact (sole_of_count (o := n.o) hk ha (by omega)).only s hs
      ((reads _ hs he).resolve_right (by intro h; have := h.2; omega)).1
  exact (sole_of_count (o := n.o) hk hb (by omega)).only s hs
    ((reads _ hs he).resolve_left (by intro h; have := h.2; omega)).1

#print axioms change_gate

/-- If the common bit can be chosen freely, use it to force the
    first later XOR reading the pair. The extra blocked position
    gives the seventh deletion. -/
theorem free_pair (h : Fork σ n a g G p) (hs : Sub (side σ a g p b) τ)
    (hp : 10 < phi11 τ) (hf : Fixed τ.Dom (n.port g.a))
    (hf' : ∀ x, τ.Dom x → ∃ y, (side σ a g p b).Dom y ∧
      target (side σ a g p b) x = target (side σ a g p b) y ∧
      ∀ i ∈ n.X, n.v x i ≠ n.v y i ↔ i ∈ [g.a,g.b]) :
    ∃ m, Fit τ m ∧ m.price + 7 ≤ n.price := by
  obtain ⟨m,hm,_,_,_,hc,hmore⟩ := h.fix_pair hs hp hf
  by_cases hh : m.price + 7 ≤ n.price
  · exact ⟨_,hm,hh⟩
  have hr := hmore (by omega)
  obtain ⟨k,hk,honly,hh⟩ := h.change_gate hr
  let S := side σ a g p b
  have sub : Sub σ S := h.sub b
  have h0 := h.fit.sub sub
  have ex (x : Bits) : ∃ y, S.Dom y ∧ (τ.Dom x → target τ x = target S y ∧
      n.v y k.dst = false ∧ ∀ i ∈ remaining n g, n.v y i = n.v x i) := by
    by_cases hx : τ.Dom x
    · have htx := (restriction_of_sub sub.inst hs x hx).2
      cases he : n.v x k.dst with
      | false => exact ⟨_,hs.dom _ hx,fun _ => ⟨htx,he,fun _ _ => rfl⟩⟩
      | true =>
        obtain ⟨y,hy,ht,hu⟩ := hf' x hx
        have eq := hh x (sub.dom _ (hs.dom _ hx)) y (sub.dom _ hy) (by
          intro i hi
          rcases List.mem_cons.mp hi with rfl | hi
          · have hm : g.dst ∉ [g.a,g.b] := by
              intro hm
              apply h.shape.2.2.1
              rcases List.mem_cons.mp hm with e | e
              · exact e.symm ▸ h.left
              exact (List.mem_singleton.mp e).symm ▸ h.right
            exact ⟨fun ne => (ne ((h.fixed b).eq (hs.dom _ hx) hy)).elim,fun e => (hm e).elim⟩
          exact hu _ hi)
        refine ⟨_,hy,fun _ => ⟨htx.trans ht,by rw [he] at eq; exact Bool.eq_false_iff.mpr eq.symm,?_⟩⟩
        intro i hi
        have hn := ((h.remain _).mp hi).2
        exact Classical.byContradiction fun e => hn (List.mem_cons_of_mem _ ((hu i
          (List.mem_of_mem_erase (List.mem_of_mem_erase hi))).mp (Ne.symm e)))
    exact ⟨_,base S,fun e => (hx e).elim⟩
  let e (x) := Classical.choose (ex x)
  have he (x) : S.Dom (e x) := (Classical.choose_spec (ex x)).1
  have run := h0.run
  have hsnd : Sound τ.Dom (n.v ∘ e) G := by
    intro u hu
    exact (Op.pull (h.tail_sound sub _ hu) he).restrict (fun _ _ => trivial)
  have ht : Same τ.Dom (target τ) (wire (n.v ∘ e) n.o) :=
    (Same.of_eq (g := target S ∘ e) (fun x hx => ((Classical.choose_spec (ex x)).2 hx).1)).trans
      ((run.result.pull he).restrict (fun _ _ => trivial))
  have ha : Atoms τ (n.v ∘ e) (remaining n g) := by
    intro i hi
    have hu := (h0.sub hs).atoms _ (List.mem_of_mem_erase (List.mem_of_mem_erase hi))
    have same : Same τ.Dom (wire (n.v ∘ e) i) (n.port i) :=
      Same.of_eq (fun x hx => ((Classical.choose_spec (ex x)).2 hx).2.2 i hi)
    apply atom_iff.mpr
    rcases atom_iff.mp hu with hu | ⟨j,hj,hj'⟩
    · exact .inl (same.fixed hu)
    exact .inr ⟨_,hj,same.trans hj'⟩
  have hc (i) (hi : i ∈ marked g) (hn : i ∉ [g.a,g.b]) : Fixed τ.Dom (wire (n.v ∘ e) i) := by
    have eq := (List.mem_cons.mp hi).resolve_right hn
    obtain ⟨d,hd⟩ := h.fixed b
    subst i
    exact ⟨d,fun x _ => hd _ (he x)⟩
  obtain ⟨u,hu,_,_,_,_,hl⟩ := h.simultaneous hs.inst hp hsnd ht ha (fun _ h => h) hc (by
    intro t ht hh
    rw [honly t ht hh]
    exact ⟨false,fun x hx => ((Classical.choose_spec (ex x)).2 hx).2.1⟩)
  refine ⟨_,hu,hl ?_⟩
  by_cases hh : 0 < (refs G n.o).count g.a
  · exact ⟨g.a,by simp,List.count_pos_iff.mp hh⟩
  exact ⟨g.b,by simp,List.count_pos_iff.mp (by omega)⟩

#print axioms free_pair

end Fork
end KnuthNet
