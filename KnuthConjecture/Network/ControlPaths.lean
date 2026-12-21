import KnuthConjecture.Network.SelectorCodes

set_option autoImplicit false

/-! # Locating affine controls before contracting the comparison -/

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

theorem primary_initial (pack : Packed n) (he : e ∈ n.U ++ ids n.G) (hx : x ∈ k.X)
    (ef : merged f i j e = some x) : e ∈ n.U := by
  rcases h.pre_primary pack he hx ef with ⟨hl,_⟩ | ⟨_,hr⟩
  · exact List.mem_append_left _ hl
  exact List.mem_append_right _ (hr.aux h.turn h.fit.run.lin).1

theorem packed_at (pack : Packed n) (ha : A ∈ k.G)
    (hx : x ∈ k.X) (hy : y ∈ k.X) (ne : x ≠ y) (ax : A.reads x) (ay : A.reads y) :
    A.conj = true := by
  obtain ⟨C,hc,im⟩ := h.origin ha
  obtain ⟨l,cl,el⟩ := Box.reads.preimage im ax
  obtain ⟨r,cr,er⟩ := Box.reads.preimage im ay
  have ul := h.primary_initial pack (h.fit.run.chain.cover _ (cl.refs hc _)) hx el
  have ur := h.primary_initial pack (h.fit.run.chain.cover _ (cr.refs hc _)) hy er
  have lr : l ≠ r := fun e => ne (Option.some.inj (el.symm.trans (e ▸ er)))
  rw [← (Box.of_image im).2.2.2]
  rcases Box.inputs cl cr lr with ⟨a,b⟩ | ⟨a,b⟩ <;> apply pack C hc <;> simp [a,b,ul,ur]

theorem aux_old (hy : c ∈ k.Y) : c ∈ n.U := by
  have hm := h.glue.subset hy
  rw [h.rename.aux] at hm
  obtain ⟨l,hl,cl⟩ := List.mem_flatten.mp (h.trace.run.lin.square.det.mem hm)
  obtain ⟨j,hj,_⟩ := h.trace.reduction
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp (hj.shape.mem_iff.mp hl)
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp cl
  have sub (L) (hl : L ∈ (n.turn q r).R.map (omitNames [q])) : L ⊆ n.U := by
    obtain ⟨S,hs,rfl⟩ := List.mem_map.mp hl
    exact fun _ e => h.turn.names.mem_iff.mpr (h.run.lin.rows _
      (List.mem_flatten.mpr ⟨_,hs,(mem_omit.mp e).1⟩))
  exact hj.closed (fun x => x ∈ n.U) (fun _ h _ _ _ _ => sub _ h)
    _ (sub _ (List.mem_filter.mp hL).1 he)

theorem to_aux (hy : c ∈ k.Y) (ef : merged f i j e = some c) : f e = some c := by
  have hi : i ∈ k.X := by rw [h.names];exact (List.mem_erase_of_ne h.ne).mpr h.left
  obtain ⟨l,el,ec⟩ := merged.name.mp ef
  exact (replaceName.eq (Ne.symm (h.eq.fit.run.lin.sep hi hy)) l).mp ec |>.1 ▸ el

theorem pre_aux (hy : c ∈ k.Y) (he : e ∈ n.U) (ef : f e = some c) :
    e ∈ n.Y ∧ (e = c ∨ ∃ L ∈ n.R.erase r, L.Perm [q,e,c]) := by
  constructor
  · apply (List.mem_append.mp he).resolve_left
    intro hx
    have eq := Option.some.inj ((h.trace.identity e (h.old ▸ hx)).symm.trans ef)
    subst e
    have hm := h.glue.subset hy
    rw [h.rename.aux] at hm
    exact h.trace.run.lin.out hm (h.old ▸ hx)
  by_cases eq : e = c
  · exact .inl eq
  exact .inr (h.trace.pair_of_width (fun L hl => (single_width h.basic q _ (List.mem_of_mem_erase hl)).2)
    (fun s hs t ht => h.no_repeat s (List.mem_of_mem_erase hs) t (List.mem_of_mem_erase ht))
    (h.turn.names.mem_iff.mp he) ef eq)

theorem fed_aux (hy : c ∈ k.Y) (hg : g ∈ n.G) (ef : f g.dst = some c) :
    g.reads q ∧ ∃ l, g.reads l ∧ f l = some c := by
  have ne : g.dst ≠ c :=
    fun e => h.fit.run.chain.sep (h.aux_old hy) (mem_ids.mpr ⟨_,hg,e⟩)
  have step := h.trace.action g hg
  have hh : ∃ y, g.reads y ∧ f y = none ∧ g.receives f c := by
    cases ea : f g.a <;> cases eb : f g.b <;>
      simp only [Box.step,ea,eb,ef,Option.some.injEq,reduceCtorEq,or_false] at step
    · exact ⟨_,.inl rfl,ea,.inr (eb.trans (congrArg some step.symm))⟩
    · exact ⟨_,.inr rfl,eb,.inl (ea.trans (congrArg some step.symm))⟩
    exact (ne step.symm).elim
  obtain ⟨y,ty,ey,ti⟩ := hh
  exact ⟨h.unique_mark (h.fit.run.chain.cover _ (ty.refs hg _)) ey ▸ ty,ti.name⟩

end PairTrace
end KnuthNet
