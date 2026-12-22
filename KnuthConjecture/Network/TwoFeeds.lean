import KnuthConjecture.Network.ShortRows

set_option autoImplicit false

/-! # The two possible sources of a transmitted primary -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c l s : Nat} {R S : Row}

theorem Box.reads.eq (hq : g.reads q) (hi : g.reads i) (hj : g.reads j)
    (ni : q ≠ i) (nj : q ≠ j) : i = j := by
  rcases Box.inputs hq hi ni with ⟨eq,ei⟩ | ⟨ei,eq⟩ <;>
    simp [Box.reads,eq,ei,Ne.symm nj] at hj <;> exact hj.symm

theorem Box.receives.eq (hq : g.reads q) (hf : f q = none)
    (hi : g.receives f i) (hj : g.receives f j) : i = j := by
  rcases hq with rfl | rfl <;> simp [Box.receives,hf] at hi hj <;>
    exact Option.some.inj (hi.symm.trans hj)

/-- A gate transmitting a particular name along the trace. -/
structure GateFeed (n : Net) (f : Wiring) (q i x : Nat) : Prop where
  out : f x = some i
  gate : ∃ t ∈ n.G, t.dst = x ∧ t.reads q ∧ t.receives f i

def StartFeed (n : Net) (f : Wiring) (q i x : Nat) : Prop :=
  GateFeed n f q i x ∨ (∃ L ∈ n.R, L.Perm [q,x,i])

theorem GateFeed.arg (ht : GateFeed n f q i x) (hq : f q = none) :
    ∃ t ∈ n.G, t.dst = x ∧ t.reads q ∧ ∃ z, t.reads z ∧ z ≠ q ∧ f z = some i := by
  obtain ⟨t,hm,ex,he,hf⟩ := ht.gate
  refine ⟨_,hm,ex,he,?_⟩
  rcases hf with hi | hi
  · exact ⟨_,.inl rfl,fun e => by rw [e,hq] at hi;contradiction,hi⟩
  exact ⟨_,.inr rfl,fun e => by rw [e,hq] at hi;contradiction,hi⟩

namespace RepeatFace
variable (h : RepeatFace σ τ n m k a q g p b f)
include h

theorem unique_end (hx : GateFeed n f g.dst i x) (hy : GateFeed n f g.dst j y) :
    i = j ∧ x = y := by
  obtain ⟨r,hr,rx,rg,ri⟩ := hx.gate
  obtain ⟨t,ht,ty,tg,tj⟩ := hy.gate
  obtain rfl := (sole_of_count hr rg h.single).only _ ht tg
  exact ⟨Box.receives.eq rg h.fix ri tj,rx.symm.trans ty⟩

theorem unique_start (hi : i ∈ k.X) (hj : j ∈ k.X)
    (hx : StartFeed n f q i x) (hy : StartFeed n f q j y) : i = j ∧ x = y := by
  have two {t x i} (he : GateFeed n f q i x) (ht : t ∈ n.G) (eq : t.dst = x) (tq : t.reads q) :=
    Net.two_uses h.gate h.arg ht tq (fun e => by
      have hh := he.out
      rw [← eq,← e,h.fix] at hh
      contradiction) (List.mem_append_left _ h.prim.input) (Nat.le_of_eq h.twice)
  rcases hx with hx | ⟨R,hr,er⟩ <;> rcases hy with hy | ⟨S,hs,es⟩
  · obtain ⟨t,ht,ex,tq,ti⟩ := hx.gate
    obtain ⟨l,hl,ey,lq,lj⟩ := hy.gate
    have e := (two hx ht ex tq).2.2 _ hl lq
    have ne : l ≠ g := fun eq => by
      have := hy.out;rw [← ey,eq,h.fix] at this;contradiction
    obtain rfl := e.resolve_left ne
    exact ⟨Box.receives.eq lq h.mark ti lj,ex.symm.trans ey⟩
  · obtain ⟨t,ht,ex,tq,_⟩ := hx.gate
    exact ((two hx ht ex tq).1 (List.mem_flatten.mpr ⟨_,hs,es.mem_iff.mpr (by simp)⟩)).elim
  · obtain ⟨l,hl,ey,lq,_⟩ := hy.gate
    exact ((two hy hl ey lq).1 (List.mem_flatten.mpr ⟨_,hr,er.mem_iff.mpr (by simp)⟩)).elim
  have e : R = S := by
    apply Classical.byContradiction
    intro ne
    have pe := (List.perm_cons_erase hr).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne (Ne.symm ne)).mpr hs)).cons _)
    have hc := h.twice
    rw [n.degree (List.mem_append_left _ h.prim.input),pe.flatten.count_eq] at hc
    simp only [List.flatten_cons,List.count_append,er.count_eq,es.count_eq,List.count_cons,
      beq_self_eq_true,ite_true] at hc
    have := List.count_pos_iff.mpr (h.arg.refs h.gate n.o)
    omega
  subst S
  have aux {x i} (hi : i ∈ k.X) (e : R.Perm [q,x,i]) : x ∈ n.Y := by
    obtain ⟨w,hw,hm,_⟩ := (h.opt.run.lin.square.perm (List.perm_cons_erase hr)).pick
    have := e.mem_iff.mp hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at this
    rcases this with rfl | rfl | rfl
    · exact (h.opt.run.lin.out hw h.prim.input).elim
    · exact hw
    exact (h.opt.run.lin.out hw (h.old hi).1).elim
  have tail := (er.symm.trans es).cons_inv
  have eq := List.mem_cons.mp (tail.mem_iff.mp List.mem_cons_self)
  have ex := eq.resolve_right (fun e => h.fit.run.lin.out (aux hi er)
    ((List.mem_singleton.mp e).symm ▸ (h.old hj).1))
  subst y
  exact ⟨List.mem_singleton.mp (tail.cons_inv.mem_iff.mp List.mem_cons_self),rfl⟩

theorem source (hx : x ∈ n.U ++ ids n.G)
    (ex : f x = some i) (hn : x ≠ i) :
    StartFeed n f q i x ∨ GateFeed n f g.dst i x := by
  rcases List.mem_append.mp hx with hx | hx
  · exact .inl (.inr (h.trace.pair_orig h.basic (h.opt.no_pair h.varies h.basic.normal) hx ex hn))
  obtain ⟨t,ht,rfl⟩ := mem_ids.mp hx
  have step := h.trace.action t ht
  have hh : ∃ y, t.reads y ∧ f y = none ∧ t.receives f i := by
    cases ea : f t.a <;> cases eb : f t.b <;>
      simp only [Box.step,ea,eb,ex,Option.some.injEq,reduceCtorEq,or_false] at step
    · exact ⟨_,.inl rfl,ea,.inr (eb.trans (congrArg some step.symm))⟩
    · exact ⟨_,.inr rfl,eb,.inl (ea.trans (congrArg some step.symm))⟩
    exact (hn step.symm).elim
  obtain ⟨y,ty,ey,ti⟩ := hh
  have key := h.marks _ (h.fit.run.chain.cover _ (ty.refs ht _)) ey
  simp at key
  rcases key with rfl | rfl
  · exact .inl (.inl ⟨ex,_,ht,rfl,ty,ti⟩)
  exact .inr ⟨ex,_,ht,rfl,ty,ti⟩

end RepeatFace
end KnuthNet
