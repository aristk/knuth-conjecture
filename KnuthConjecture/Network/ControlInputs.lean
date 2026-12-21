import KnuthConjecture.Network.ControlPaths

set_option autoImplicit false

/-! # The other position of a corrected comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem unique_reader (cr : Corrected n q r x) (hg : g ∈ n.G) (gq : g.reads q)
    (ht : T ∈ n.G) (tq : T.reads q) : g = T := by
  obtain ⟨_,⟨_,s,hs,eq⟩⟩ := cr
  apply Classical.byContradiction
  intro ne
  exact (Net.two_uses (n := n.turn q r) hg gq ht tq ne (List.mem_append_left _ List.mem_cons_self)
    (Nat.le_of_eq h.twice)).1 (List.mem_flatten.mpr ⟨_,hs,eq.mem_iff.mpr (by simp)⟩)

theorem no_link (cr : Corrected n q r x) (ht : AndInput n q) (hy : c ∈ k.Y)
    (he : e ∈ n.U) (ef : f e = some c) : e = c := by
  obtain ⟨hy',hc⟩ := h.pre_aux hy he ef
  apply hc.resolve_right
  rintro ⟨L,hl,el⟩
  obtain ⟨l,row⟩ := cr
  obtain ⟨S,hs,es⟩ := row.row
  have ec : c ∈ n.Y := by
    have hu := h.aux_old hy
    apply (List.mem_append.mp hu).resolve_left
    have hm := h.glue.subset hy
    rw [h.rename.aux] at hm
    exact fun hx => h.trace.run.lin.out hm (h.old ▸ hx)
  obtain rfl := h.third_row hs es ht L hl (el.mem_iff.mpr (by simp))
  have mem := (es.symm.trans el).mem_iff.mp (by simp : x ∈ [q,l,x])
  simp [h.fit.run.lin.sep row.input h.turn.aux,h.fit.run.lin.sep row.input hy',
    h.fit.run.lin.sep row.input ec] at mem

theorem control_input (pack : Packed n) (cr : Corrected n q r x) (hy : c ∈ k.Y)
    (he : e ∈ n.U ++ ids n.G) (ef : merged f i j e = some c) :
    (e ∈ n.Y ∧ (AndInput n q → e = c)) ∨
    ∃ T ∈ n.G, T.conj = true ∧ T.reads q ∧ T.reads c ∧ T.dst = e := by
  have ef' := h.to_aux hy ef
  rcases List.mem_append.mp he with hu | hd
  · exact .inl ⟨(h.pre_aux hy hu ef').1,fun ht => h.no_link cr ht hy hu ef'⟩
  obtain ⟨T,ht,rfl⟩ := mem_ids.mp hd
  obtain ⟨tq,l,tl,fl⟩ := h.fed_aux hy ht ef'
  have ul := (List.mem_append.mp (h.fit.run.chain.cover _ (tl.refs ht _))).resolve_right (by
    intro mem
    obtain ⟨g,hg,rfl⟩ := mem_ids.mp mem
    obtain rfl := h.unique_reader cr hg (h.fed_aux hy hg fl).1 ht tq
    exact h.fit.run.chain.no_self hg tl)
  have nq : q ≠ l := by intro e;rw [← e,h.mark] at fl;contradiction
  have uq : q ∈ n.U := List.mem_append_right _ h.turn.aux
  have ac : T.conj = true := by
    rcases Box.inputs tq tl nq with ⟨a,b⟩ | ⟨a,b⟩ <;> apply pack T ht <;> simp [a,b,ul,uq]
  exact .inr ⟨_,ht,ac,tq,h.no_link cr ⟨_,ht,ac,tq⟩ hy ul fl ▸ tl,rfl⟩

theorem row_mixer (pack : Packed n) (hx : x ∈ k.X) (hy : y ∈ k.X) (ne : x ≠ y)
    (hm : Mixer k x y c) (no : ∀ A ∈ k.G, A.dst = c → A.conj = true → A.reads x → A.reads y → False) :
    c ∈ k.Y ∧ ∃ L ∈ k.R, L.Perm [x,c,y] := by
  rcases hm with ⟨A,ha,eq,ax,ay⟩ | ⟨L,hl,el⟩
  · exact (no A ha eq (h.packed_at pack ha hx hy ne ax ay) ax ay).elim
  obtain ⟨l,hum,mem,_⟩ := (h.eq.fit.run.lin.square.perm (List.perm_cons_erase hl)).pick
  have := el.mem_iff.mp mem
  simp [h.eq.fit.run.lin.sep hx hum |>.symm,h.eq.fit.run.lin.sep hy hum |>.symm] at this
  exact ⟨this ▸ hum,_,hl,el⟩

end PairTrace
end KnuthNet
