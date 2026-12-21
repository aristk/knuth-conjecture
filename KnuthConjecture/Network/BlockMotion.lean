import KnuthConjecture.Network.PrimaryRewire

set_option autoImplicit false

/-! # The lost operand cannot transmit either of the projected primaries -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {U : List Nat} {G : Program} {o q i j u p : Nat} {g r : Box}
  {D : Domain} {v : Values} {f : Wiring} {n m k : Net}
  {σ τ : State145} {a : Nat → Nat} {b : Bool} {x y : Bits}

private theorem next (h : Op D b (wire v i) (wire v j) (wire v p))
    (hf : Fixed D (wire v i))
    (he : Fixed D (wire v j) ∨ Same D (wire v j) (wire v u)) :
    Fixed D (wire v p) ∨ Same D (wire v p) (wire v u) := by
  rcases h.fixed_left hf with hc | hl
  · exact .inl hc
  exact he.imp hl.fixed hl.trans

/-- On the opposite side the signals routed to i before the block
    are constants or copies of i. -/
theorem Chain.before_block (h : Chain U G o) (hs : Sound D v G)
    (ha : Action f G) (hg : g ∈ G) (hc : ∀ t ∈ G, f t.dst = none → t = g)
    (hu : ∀ j ∈ U, (f j = none → Fixed D (wire v j)) ∧
      (f j = some i → Fixed D (wire v j) ∨ Same D (wire v j) (wire v i)))
    (hr : g.receives f i) (hf : f g.a = none ∨ f g.b = none) :
    Fixed D (wire v g.dst) ∨ Same D (wire v g.dst) (wire v i) := by
  induction G generalizing U with
  | nil => contradiction
  | cons t G ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · rcases hr with a | b <;> rcases hf with c | d
      · rw [c] at a; contradiction
      · exact next (Op.swap hs.head) ((hu _ h.2.1).1 d) ((hu _ h.1).2 a)
      · exact next hs.head ((hu _ h.1).1 c) ((hu _ h.2.1).2 b)
      rw [d] at b; contradiction
    have ne : f t.dst ≠ none := fun e => h.2.2.2.sep List.mem_cons_self
      (mem_ids.mpr ⟨_,hg,congrArg Box.dst (hc _ List.mem_cons_self e).symm⟩)
    apply ih h.2.2.2 hs.tail ha.tail hg (fun _ hm => hc _ (List.mem_cons_of_mem _ hm))
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · refine ⟨fun e => (ne e).elim,?_⟩
      intro e
      have hh := ha.head
      cases ex : f t.a <;> cases ey : f t.b <;>
        simp only [Box.step,ex,ey,e,Option.some.injEq,reduceCtorEq,or_false] at hh
      · exact next hs.head ((hu _ h.1).1 ex) ((hu _ h.2.1).2 (ey.trans (congrArg some hh.symm)))
      · exact next (Op.swap hs.head) ((hu _ h.2.1).1 ey) ((hu _ h.1).2 (ex.trans (congrArg some hh.symm)))
      exact .inr (hh.symm ▸ Same.refl _ _)
    exact hu _ hj

namespace RepeatedAnd

variable (h : RepeatedAnd σ τ n a q g p b)
include h

theorem internal (pr : BlockTrace τ n m k a q g f) (t) (ht : t ∈ n.G) (he : f t.dst = none) : t = g :=
  h.fit.run.chain.same_box ht h.gate (List.mem_singleton.mp ((List.mem_cons.mp
    (pr.marks _ (List.mem_append_right _ (mem_ids.mpr ⟨_,ht,rfl⟩)) he)).resolve_left fun e =>
    h.fit.run.chain.sep (List.mem_append_left _ h.prim.input) (mem_ids.mpr ⟨_,ht,e⟩)))

theorem no_loss (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j) :
    ¬g.receives f i := by
  intro hit
  let E := fun x => σ.Dom x ∧ x (a q) = !b
  have sub : ∀ x, E x → σ.Dom x := fun _ h => h.1
  have fix : ∀ t ∈ [q], Fixed E (n.port t) := by
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact (h.prim.same.restrict sub).fixed ⟨_,fun _ h => h.2⟩
  have hc := (pr.trace.transport (h.fit.run.holds.restrict sub) fix).2
  have fq := (pr.trace.marks q (List.mem_append_left _ h.prim.input)).mpr (by simp)
  apply h.no_opposite hm.direct (old pr hm.left).1
  apply h.fit.run.chain.before_block (h.fit.run.sound.restrict sub) pr.trace.action h.gate
    (h.internal pr) _ hit (h.arg.marked fq)
  intro t ht
  have hh := hc t ht
  exact ⟨fun e => fix _ ((pr.trace.marks _ ht).mp e),fun e => .inr (by rwa [e] at hh)⟩

omit h in
theorem _root_.KnuthNet.InputTrace.unique_route
    (pr : InputTrace τ.Dom (target τ) n m [q] f) (run : Runs σ.Dom (target σ) n)
    (hq : q ∈ n.X) (qi : q ≠ i) (hi' : i ∈ m.X) (di : m.d i = 1)
    (loss : ∀ t ∈ n.G, f t.dst = none → ¬t.receives f i)
    (hr : r ∈ m.G) (hi : r.reads i)
    (hx : σ.Dom x) (hy : σ.Dom y) (same : ∀ t ∈ n.X, t ≠ i → n.v x t = n.v y t)
    (ho : target σ x ≠ target σ y) : n.v x r.dst ≠ n.v y r.dst := by
  obtain ⟨hn,hsole⟩ := Net.private_reader hi' di hr hi
  let C (z : Bits) := σ.Dom z ∧ n.v z q = n.v x q
  have cx : C x := ⟨hx,rfl⟩
  have cy : C y := ⟨hy,(same q hq qi).symm⟩
  obtain ⟨hh,hf⟩ := pr.transport (E := C)
    (fun _ hu => (run.holds _ hu).restrict (fun _ h => h.1)) (by
      intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨_,fun _ h => h.2⟩)
  have keep := pr.run.lin.other_wires (n := m) hi' hn (fun _ ht => (hh _ ht).eq cx cy)
    (fun l hl => same _ (mem_omit.mp (pr.inputs ▸ hl)).1)
  have init (l) (hl : l ∈ n.U) (he : n.v x l ≠ n.v y l) : f l = some i := by
    have neq : signal n.v (f l) x ≠ signal n.v (f l) y := fun e => he ((hf _ hl).agree cx cy e)
    cases eq : f l with
    | none => rw [eq] at neq; exact (neq rfl).elim
    | some t =>
      rw [eq] at neq
      exact congrArg some (Classical.byContradiction fun e => neq (keep t (pr.arrives _ hl _ eq) e))
  intro e
  apply hsole.out
  symm
  apply Option.some.inj
  rw [← pr.output]
  refine run.chain.track_change run.sound hx hy (fun t => f t = some i) init ?_
    (fun eq => ho (run.result.agree hx hy eq))
  intro t ht ne hit
  have na : f t.dst ≠ none := fun eq => loss t ht eq hit
  have hh := pr.action t ht
  cases ex : f t.a <;> cases ey : f t.b <;> simp only [Box.step,ex,ey] at hh hit
  · contradiction
  · exact (hh.resolve_right na).trans (hit.resolve_left (by simp))
  · exact (hh.resolve_right na).trans (hit.resolve_right (by simp))
  rename_i l r'
  have mem : {t with a := l, b := r'} ∈ m.G := by
    rw [pr.prog]
    exact List.mem_filterMap.mpr ⟨_,ht,by simp [Box.image,ex,ey]⟩
  have same' := hsole.only _ mem (hit.imp (fun e => (Option.some.inj e).symm)
    (fun e => (Option.some.inj e).symm))
  have val := congrArg Box.dst same'
  change t.dst = r.dst at val
  exact (ne (val.symm ▸ e)).elim

theorem routed (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j)
    (hr : r ∈ k.G) (hi : r.reads i)
    (hx : σ.Dom x) (hy : σ.Dom y) (same : ∀ t ∈ n.X, t ≠ i → n.v x t = n.v y t)
    (ho : target σ x ≠ target σ y) : n.v x r.dst ≠ n.v y r.dst :=
  pr.trace.unique_route h.fit.run h.prim.input (old pr hm.left).2 (pr.inputs ▸ hm.left)
    ((pr.degree i hm.left).symm.trans hm.first)
    (fun t ht eq hit => h.no_loss pr hm (h.internal pr t ht eq ▸ hit))
    (pr.gates ▸ hr) hi hx hy same ho

end RepeatedAnd

#print axioms RepeatedAnd.routed

end KnuthNet
