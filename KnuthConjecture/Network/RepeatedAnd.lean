import KnuthConjecture.Network.OneBlock

set_option autoImplicit false

/-! # Exact restriction at a repeated primary on an AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {q p i j u : Nat}
  {g t : Box} {f : Wiring} {b : Bool}

structure RepeatedAnd (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat)
    (g : Box) (p : Nat) (b : Bool) : Prop extends MainCase σ n a where
  prim : Primary σ n q (a q) p
  twice : n.d q = 2
  gate : g ∈ n.G
  conj : g.conj = true
  arg : g.reads q
  chart : τ = cut11 σ (input11 (a q)) p b
  fixed : Fixed τ.Dom (n.port g.dst)

theorem MainCase.repeated (h : MainCase σ n a) (hq : q ∈ n.X) (hd : n.d q = 2)
    (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads q) :
    ∃ τ p b, RepeatedAnd σ τ n a q g p b := by
  obtain ⟨p,hp⟩ := h.reads.primary h.inst h.opt h.basic hq
  obtain ⟨b,hb⟩ := hp.blocking_side hg hc hr
  exact ⟨_,_,_,h,hp,hd,hg,hc,hr,rfl,hb⟩

structure BlockTrace (τ : State145) (n m k : Net) (a : Nat → Nat)
    (q : Nat) (g : Box) (f : Wiring) : Prop where
  trace : InputTrace τ.Dom (target τ) n m [q] f
  opt : Opt τ.Dom (target τ) (Input τ) m
  eq : Equality τ k a
  inputs : k.X = m.X
  gates : k.G = m.G
  value : k.v = n.v
  degree : ∀ i ∈ k.X, k.d i = m.d i
  block : blocked f g = true
  single : (refs n.G n.o).count g.dst ≤ 1
  marks : ∀ i ∈ n.U ++ ids n.G, f i = none → i ∈ [q,g.dst]

namespace RepeatedAnd

variable (h : RepeatedAnd σ τ n a q g p b)
include h

theorem unbalanced : ¬Balanced σ := by
  intro he
  have := (h.ports he g h.gate h.conj q h.prim.input h.arg).1
  have := h.twice
  omega

theorem cut : IsolatedCut σ τ (a q) (xor (σ.sign (a q)) b) := by
  rw [h.chart]
  exact (isolated_of_free h.free h.prim.real).primary h.inst h.prim.real
    (by have := h.big; omega) h.prim.pivot h.prim.odd b

theorem face : Face σ τ (input11 (a q)) b := by
  have := h.cut.clean
  rw [h.chart] at this ⊢
  exact Face.cut h.inst h.free (coordinateEvaluation_boolLinear _) h.prim.pivot h.prim.odd this

theorem project : ∃ m k f, BlockTrace τ n m k a q g f := by
  have hp := h.big
  have hd := h.twice
  have ht := h.cut
  have := ht.price
  have := ht.rank
  have := h.price
  have nc := nonconstant ht.clean (by omega)
  have no := nonconstant h.inst (by omega)
  have sub := h.face.sub
  have run := (h.fit.sub sub).run
  have hq := h.prim.input
  have fixed : Fixed τ.Dom (n.port q) := by rw [h.chart]; exact h.prim.fixed b
  obtain ⟨m,f,tr⟩ := run.trace_inputs h.basic.live nc (M := [q]) (by simp [hq])
    (by simp) (by simpa) (fun _ hm => (single_width h.basic q _ hm).1)
  have read : Reads τ m a := by
    intro i hi
    rw [tr.inputs] at hi
    obtain ⟨hi,hn⟩ := mem_omit.mp hi
    refine ⟨ht.clean.normal.realSub _ ((ht.real _).mpr ⟨h.read_real (List.mem_map_of_mem hi),
      fun e => hn (List.mem_singleton.mpr (h.reads.injective h.opt no hi hq e))⟩),?_⟩
    rw [Net.port,tr.val]
    exact (h.reads _ hi).2.restrict sub.dom
  have price := tr.price
  simp at price
  have fit := read.fit (inst11_of_inst37 ht.clean) tr.run
  have := h.lowerIH.large fit (by omega) (by omega)
  have qu := List.mem_append_left n.Y hq
  have hm := (tr.marks q qu).mpr (by simp)
  have fix := tr.force g h.gate (h.arg.marked hm) h.fixed
  obtain ⟨bl,cnt,marks⟩ := h.opt.solo_block no qu tr.action (by intro i hi; rw [tr.marks _ hi]; simp)
    (by omega) h.gate fix
  have := bonus.block h.gate bl n.o
  have ho := h.lowerIH.same fit (by omega) (by omega) (by omega)
  obtain ⟨k,hk,hb,pk,hx,hv,hg,he,_,hc⟩ := ho.tidy_with nc tr.run.holds
  refine ⟨m,k,f,tr,ho,⟨ht.clean,by omega,by omega,hk,hb,?_,
    fun _ hi hl => h.lowerIH _ hi (by omega),fun _ hi hl => h.rankIH _ hi (by omega)⟩,
    hx,hg,hv.trans tr.val,?_,bl,cnt,marks⟩
  · intro i hi
    rw [Net.port,hv]
    exact read _ (hx ▸ hi)
  intro i hi
  have hm : i ∈ m.X := hx ▸ hi
  rw [k.degree (List.mem_append_left _ hi),m.degree (List.mem_append_left _ hm),hc i hm,hg,he]

theorem aligned : Aligned τ := by
  obtain ⟨_,_,_,pr⟩ := h.project
  exact h.below.balance _ h.cut.clean (Nat.le_of_eq h.cut.rank) _ _ pr.eq

theorem ports_after (pr : BlockTrace τ n m k a q g f) : Ports τ k a :=
  h.below.ports _ h.cut.clean (Nat.le_of_eq h.cut.rank) _ _ pr.eq

theorem single : (refs n.G n.o).count g.dst = 1 := by
  obtain ⟨_,_,_,pr⟩ := h.project
  have := pr.single
  have := List.count_pos_iff.mpr (h.basic.live _ h.gate)
  omega

theorem partner (hi : i ∈ n.X) (ne : i ≠ q) (he : g.reads i) : n.d i = 2 := by
  obtain ⟨_,_,f,pr⟩ := h.project
  have fix := (show f g.dst = none from by have := pr.block; simp [blocked] at this; exact this.1)
  have := pr.trace.no_private_primary h.opt.run.chain pr.opt h.prim.input h.gate h.arg fix hi ne he
  have := h.degrees hi
  omega

theorem branch (hi : i ∈ ids n.G) (he : g.reads i) : 2 ≤ (refs n.G n.o).count i := by
  obtain ⟨_,_,f,pr⟩ := h.project
  have fix := (show f g.dst = none from by have := pr.block; simp [blocked] at this; exact this.1)
  exact pr.trace.no_private_gate h.opt pr.opt.live h.prim.input h.gate h.arg fix pr.marks hi he

omit h in
theorem old (pr : BlockTrace τ n m k a q g f) (hi : i ∈ k.X) : i ∈ n.X ∧ q ≠ i := by
  rw [pr.inputs,pr.trace.inputs] at hi
  simpa [mem_omit,ne_comm] using hi

theorem unread (pr : BlockTrace τ n m k a q g f) (ht : Mounted τ k a u i j) :
    u ∉ n.X.map a := by
  intro hm
  obtain ⟨t,ht',et⟩ := List.mem_map.mp hm
  have ne : t ≠ q := by
    rintro rfl
    exact h.face.outside (ht.direct.rel.real _ (by simp : u ∈ [u,a i,a j])) et.symm
  exact ht.unread (List.mem_map.mpr ⟨t,by rw [pr.inputs,pr.trace.inputs]; exact mem_omit.mpr ⟨ht',by simp [ne]⟩,et⟩)

end RepeatedAnd

#print axioms RepeatedAnd.branch
#print axioms RepeatedAnd.partner

end KnuthNet
