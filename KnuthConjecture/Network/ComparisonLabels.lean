import KnuthConjecture.Network.OneDefect

set_option autoImplicit false

/-! # Lifting the labels on the side where both signs agree -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {v w δ : Bits} {T : Box}

theorem Box.valid_of_diff {D : Domain} {l : Values} (h : g.ok D l) (hv : D v) (hw : D w)
    (hc : g.conj = true → l v g.a = l w g.a ∧ l v g.b = l w g.b) :
    g.valid (xorDir (l v) (l w)) := by
  unfold Box.ok Op at h
  split at h
  · rename_i he
    obtain ⟨ha,hb⟩ := hc he
    obtain ⟨_,_,eq⟩ := h
    have same : l v g.dst = l w g.dst := eq.agree hv hw (by simp [wire,ha,hb])
    simp [Box.valid,xorDir,same,ha,hb]
  rename_i he
  exact ⟨(h.diff hv hw).trans (xor_exchange _ _ _ _),fun e => (he e).elim⟩

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem unchanged (hv : τ.Dom v) (hw : τ.Dom w) (hd : Labels k δ)
    (hx : ∀ t ∈ k.X, xor (k.v v t) (k.v w t) = δ t)
    (hg : g ∈ n.G) (hc : g.conj = true) (hn : ¬g.reads q) :
    n.v v g.a = n.v w g.a ∧ n.v v g.b = n.v w g.b := by
  obtain ⟨u,t,ea,eb,hm⟩ := h.trace.image h.run.chain h.diff h.zero hg hn
  have hk : replaceBox i j {g with a := u, b := t} ∈ k.G := by
    rw [h.gates,h.rename.gates]
    exact List.mem_map_of_mem hm
  obtain ⟨ha,hb⟩ := (hd.gates _ hk).2 hc
  obtain ⟨ra,rb⟩ := box_refs hk k.o
  have eq (s l) (hs : s ∈ refs n.G n.o) (he : f s = some l)
      (hl : replaceName i j l ∈ refs k.G k.o) (hz : δ (replaceName i j l) = false) :
      n.v v s = n.v w s := by
    have hh := bxor_false145 ((hd.diff h.eq.fit.run hv hw hx _
      (h.eq.fit.run.chain.cover _ hl)).trans hz)
    rw [h.total] at hh
    have hf := h.trace.faithful s (h.run.chain.cover _ hs)
    rw [he] at hf
    apply hf.agree hv hw
    unfold replaceName at hh
    split at hh
    · rename_i e; subst l
      have same : Same τ.Dom (n.port i) (n.port j) := by rw [h.cmp.chart];exact h.clash b
      exact same.symm.agree hv hw hh
    exact hh
  exact ⟨eq _ _ (box_refs hg n.o).1 ea ra ha,eq _ _ (box_refs hg n.o).2 eb rb hb⟩

theorem needs_and (hs : Symmetry τ k a) : AndInput n q := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨s,hz,ne,w,hw,read⟩ := hs
  have ht := hz.lift h.cmp.sub.dom
  have hd := dom_translate (base τ) hz
  have hx t (e : t ∈ k.X) : xor (k.v τ.x0 t) (k.v (xorDir τ.x0 s) t) = w t := by
    rw [h.total,read _ e]
    exact h.reads.delta ht (h.cmp.sub.dom _ (base τ)) _ (h.before e).1
  have he := h.fit.run.labels (h.cmp.sub.dom _ (base τ)) (h.cmp.sub.dom _ hd)
    (fun g hg hc => h.unchanged (base τ) hd hw hx hg hc fun e => hn ⟨_,hg,hc,e⟩)
  exact h.asymmetric ⟨_,ht,ne,_,he,h.reads.delta ht (h.cmp.sub.dom _ (base τ))⟩

theorem assign (hs : LA k) :
    ∃ w, PartialLabels n w (fun g => g.conj = true ∧ g.reads q) ∧ w q = false ∧
      ∀ g ∈ n.G, w g.dst = xor (w g.a) (w g.b) := by
  obtain ⟨u,hu,hu',ho⟩ := hs
  obtain ⟨s,hz,flip⟩ := balanced_flip h.fit.inst h.balanced
  have ht : Shift τ s := h.cmp.on_plane hz (by simp [xor11,flip _ h.cmp.left,flip _ h.cmp.right])
  have hd := dom_translate (base τ) ht
  have hx := h.cmp.sub.dom _ (base τ)
  have hy := h.cmp.sub.dom _ hd
  let w := xorDir (n.v τ.x0) (n.v (xorDir τ.x0 s))
  have prim l (e : l ∈ n.X) : w l = true :=
    (h.reads.delta hz hx _ e).trans (flip _ (h.read_real (List.mem_map_of_mem e)))
  have diff l (e : l ∈ k.X) : xor (k.v τ.x0 l) (k.v (xorDir τ.x0 s) l) = u l := by
    rw [h.total,hu' _ e];exact prim _ (h.before e).1
  have ok (g) (hg : g ∈ n.G) (hn : ¬(g.conj = true ∧ g.reads q)) : g.valid w :=
    Box.valid_of_diff (h.fit.run.sound _ hg) hx hy
      (fun hc => h.unchanged (base τ) hd hu diff hg hc fun he => hn ⟨hc,he⟩)
  have wq : w q = false := by
    have hf : Fixed τ.Dom (n.port q) := by rw [h.cmp.chart];exact h.fixed b
    exact (congrArg (fun t => xor t (n.v (xorDir τ.x0 s) q)) (hf.eq (base τ) hd)).trans (Bool.xor_self _)
  have out : w n.o = false := by
    have eq := h.fit.run.result.diff hx hy
    apply eq.symm.trans
    have e1 := sub_target h.fit.inst h.cmp.sub
    have e2 := hu.result h.eq.fit.run (base τ) hd diff
    exact (e1.symm.diff (base τ) hd).trans (e2.trans ho)
  refine ⟨_,⟨prim,out,fun _ e => h.fit.run.holds.diff hx hy e,ok⟩,wq,?_⟩
  intro g hg
  by_cases hn : g.conj = true ∧ g.reads q
  · have no := h.trace.no_fix h.run.chain h.apart h.zero
      (h.turn.names.mem_iff.mp (List.mem_append_right _ h.turn.aux)) hg hn.2 List.mem_cons_self
    have hf : Fixed τ.Dom (n.port q) := by rw [h.cmp.chart];exact h.fixed b
    have op := Op.restrict (h.fit.run.sound _ hg) h.cmp.sub.dom
    rcases hn.2 with ea | eb
    · rw [← ea] at op ⊢
      rw [wq,Bool.false_xor]
      exact ((op.fixed_left hf).resolve_left no).diff (base τ) hd
    rw [← eb] at op ⊢
    rw [wq,Bool.xor_false]
    exact ((op.swap.fixed_left hf).resolve_left no).diff (base τ) hd
  exact (ok _ hg hn).1

end PairTrace

#print axioms PairTrace.assign
end KnuthNet
