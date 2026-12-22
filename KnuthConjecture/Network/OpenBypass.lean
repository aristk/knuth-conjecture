import KnuthConjecture.Network.Replay

set_option autoImplicit false

/-! # Both blocked outputs must remain visible after cutting the two gates -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {D : Domain} {G H : Program} {V : List Nat} {o : Nat} {v u' : Values} {δ : Bits}

namespace OpenSum
variable (h : OpenSum σ n a q i j r p b)
include h

theorem rebuild (hg : g ∈ n.G) (ha : g.conj = true) (hq : g.reads q) (hc : g.reads c)
    (ne : c ≠ q) (same : ∀ x, σ.Dom x → u' x q = n.v x q)
    (agree : ∀ x, σ.Dom x → xor11 (a i) (a j) x = b → u' x c = n.v x c)
    (out : wire u' g.dst = n.port g.dst) : g.ok σ.Dom u' := by
  obtain ⟨d,hf⟩ := h.blocks g hg ha hq
  obtain ⟨e,he⟩ := (h.transmits hg ha hq hc ne).phase
  obtain ⟨l,hl⟩ := h.output.phase
  have op : Op σ.Dom true (wire u' q) (wire u' c) (wire u' g.dst) := by
    refine ⟨xor (!b) l,xor d e,Same.of_phase (b := d) ?_⟩
    intro x hx
    rw [out,show wire u' q x = xor l (xor11 (a i) (a j) x) from (same _ hx).trans (hl _ hx)]
    by_cases hq : xor11 (a i) (a j) x = b
    · rw [he _ ⟨hx,hq⟩,hq,show wire u' c x = n.port c x from agree _ hx hq]
      simp [Bool.xor_comm]
    have hq' := Bool.eq_not_of_ne hq
    rw [hf _ ⟨hx,hq'⟩,hq']
    simp [Bool.xor_comm]
  rw [Box.ok,ha]
  rcases Box.inputs hq hc ne.symm with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]
  · exact op
  exact op.swap

end OpenSum

namespace TwoOpen

variable (h : TwoOpen σ n a q i j r p b g T w)
include h

theorem visible (hc : Chain (g.dst :: T.dst :: n.U) G n.o)
    (hs : ∀ l ∈ G, l ∈ n.G ∧ l ≠ g ∧ l ≠ T) : g.dst ∈ refs G n.o := by
  apply Classical.byContradiction
  intro hn
  have nc := nonconstant h.inst (by have := h.big;omega)
  obtain ⟨c,hc',ne⟩ := Box.reads.other h.arg (h.opt.different nc _ h.gate)
  obtain ⟨l,hl,nl⟩ := Box.reads.other h.next (h.opt.different nc _ h.other)
  obtain ⟨d,hd⟩ := (h.transmits h.gate h.conj h.arg hc' ne).phase
  let P (t : Box) := t = g ∨ t = T
  let s (t : Box) : Sig := if t = g then fun x => xor d (n.v x c) else n.port t.dst
  obtain ⟨v,hu,fix,act⟩ := h.fit.run.chain.replay h.fit.run.sound P s n.v
  have gv : wire v g.dst = fun x => xor d (n.v x c) :=
    (fix g h.gate (.inl rfl)).trans (ite_eq_left rfl)
  have tv : wire v T.dst = n.port T.dst :=
    (fix T h.other (.inr rfl)).trans (ite_eq_right h.toTwoReaders.ne.symm)
  have inp (x) (i) (hi : i ∈ n.U) : v x i = n.v x i := congrFun (hu _ hi) _
  have ok (x) (hx : σ.Dom x) (t) (ht : t ∈ n.G) (he : t ≠ g) : Unchanged t (v x) (n.v x) := by
    by_cases eq : t = T
    · subst t
      exact fun _ _ => congrFun tv _
    exact (act _ ht (not_or.mpr ⟨he,eq⟩)).2 x hx
  have cv : Same σ.Dom (wire v g.dst) (wire v c) := by
    rw [gv]
    apply Same.of_phase (b := d)
    intro x hx
    have := h.fit.run.chain.agree_before (inp x) (ok x hx) h.gate _ hc'
    exact congrArg (xor d) this.symm
  have tr : T.ok σ.Dom v := by
    refine h.rebuild h.other h.and₂ h.next hl nl (fun _ _ => inp _ _ (List.mem_append_right _ h.turn.aux))
      ?_ tv
    intro x hx eq
    refine h.fit.run.chain.agree_before (inp x) ?_ h.other _ hl
    intro t ht _
    by_cases eg : t = g
    · subst t
      exact fun _ _ => (congrFun gv x).trans (hd _ ⟨hx,eq⟩).symm
    exact ok _ hx _ ht eg
  apply h.opt.no_duplicate nc h.gate hc'
    (fun i hi => Same.of_eq (fun _ _ => inp _ _ (List.mem_append_left _ hi)))
    (h.fit.run.holds.congr (fun _ e => Same.of_eq (fun _ _ => inp _ _ (h.fit.run.lin.rows _ e)))) _ cv
  · intro t ht ne
    by_cases eq : t = T
    · exact eq.symm ▸ tr
    exact (act _ ht (not_or.mpr ⟨ne,eq⟩)).1
  apply h.fit.run.result.trans
  apply Same.symm
  apply Same.of_eq
  intro x hx
  refine hc.agree_refs ?_ (fun _ ht => ok _ hx _ (hs _ ht).1 (hs _ ht).2.1)
  intro t ht hr
  rcases List.mem_cons.mp ht with rfl | ht
  · contradiction
  rcases List.mem_cons.mp ht with rfl | ht
  · exact congrFun tv _
  exact inp _ _ ht

end TwoOpen

#print axioms TwoOpen.visible
end KnuthNet
