import KnuthConjecture.Network.AtAnd

set_option autoImplicit false

/-! # The second use at a blocked primary and the trace of the remaining AND -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

structure RepeatFace (σ τ : State145) (n m k : Net) (a : Nat → Nat) (q : Nat)
    (g : Box) (p : Nat) (b : Bool) (f : Wiring) : Prop extends AtAnd σ τ n a q g p b where
  twice : n.d q = 2
  trace : InputTrace τ.Dom (target τ) n m [q] f
  final : Opt τ.Dom (target τ) (Input τ) m
  eq : FaceNet τ k a
  inputs : k.X = m.X
  gates : k.G = m.G
  value : k.v = n.v
  degree_eq : ∀ i ∈ k.X, k.d i = m.d i
  block : blocked f g = true
  single : (refs n.G n.o).count g.dst = 1
  marks : ∀ i ∈ n.U ++ ids n.G, f i = none → i ∈ [q,g.dst]

theorem AtAnd.repeat (h : AtAnd σ τ n a q g p b) (hd : n.d q = 2) :
    ∃ m k f, RepeatFace σ τ n m k a q g p b f := by
  obtain ⟨m,f,tr,read,fg,hb⟩ := h.trace
  have big := h.big
  have hp := h.slice.price
  have hr := h.slice.rank
  have hc := h.price
  obtain ⟨bl,cnt,marks⟩ := h.opt.solo_block h.varies (List.mem_append_left _ h.prim.input)
    tr.action (by intro i hi; rw [tr.marks _ hi]; simp) (by omega) h.gate fg
  have := bonus.block h.gate bl n.o
  have pr := tr.price
  simp at pr
  have ho := h.exact h.slice read tr.run (by omega)
  have := h.due h.slice (ho.fit (inst11_of_inst37 h.slice.clean))
  obtain ⟨k,hk,hk',pk,hx,hv,hg,he,_,deg⟩ := ho.tidy_with
    (nonconstant h.slice.clean (by omega)) tr.run.holds
  refine ⟨m,k,f,h,hd,tr,ho,⟨h.slice.clean,by omega,hk,hk',?_,h.below.earlier (by omega),
    h.range_after h.slice⟩,hx,hg,hv.trans tr.val,?_,bl,?_,marks⟩
  · intro l hl
    rw [Net.port,hv]
    exact read _ (hx ▸ hl)
  · intro l hl
    have hm : l ∈ m.X := hx ▸ hl
    rw [k.degree (List.mem_append_left _ hl),m.degree (List.mem_append_left _ hm),deg l hm,hg,he]
  have := List.count_pos_iff.mpr (h.basic.live _ h.gate)
  omega

namespace RepeatFace
variable (h : RepeatFace σ τ n m k a q g p b f)
include h

theorem partner (hi : i ∈ n.X) (ne : i ≠ q) (he : g.reads i) : n.d i = 2 := by
  obtain ⟨_,_,_,ha⟩ := h.toObstructed.block hi h.gate h.conj he
  apply ha.degree.resolve_left
  have fg : f g.dst = none := by have := h.block; simp [blocked] at this; exact this.1
  have := h.trace.no_private_primary h.opt.run.chain h.final h.prim.input h.gate h.arg fg hi ne he
  omega

theorem old (hi : i ∈ k.X) : i ∈ n.X ∧ q ≠ i := by
  rw [h.inputs,h.trace.inputs] at hi
  simpa [mem_omit,ne_comm] using hi

theorem unread (ht : Mounted τ k a u i j) : u ∉ n.X.map a := by
  rintro hm
  obtain ⟨t,ht',et⟩ := List.mem_map.mp hm
  have ne : t ≠ q := by
    rintro rfl
    exact h.face.outside (ht.direct.rel.real _ (by simp : u ∈ [u,a i,a j])) et.symm
  exact ht.unread (List.mem_map.mpr ⟨t,by rw [h.inputs,h.trace.inputs]; exact mem_omit.mpr ⟨ht',by simp [ne]⟩,et⟩)

theorem internal (ht : t ∈ n.G) (he : f t.dst = none) : t = g :=
  h.fit.run.chain.same_box ht h.gate (List.mem_singleton.mp ((List.mem_cons.mp
    (h.marks _ (List.mem_append_right _ (mem_ids.mpr ⟨_,ht,rfl⟩)) he)).resolve_left fun e =>
    h.fit.run.chain.sep (List.mem_append_left _ h.prim.input) (mem_ids.mpr ⟨_,ht,e⟩)))

theorem fix : f g.dst = none := by
  have := h.block
  simp [blocked] at this
  exact this.1

theorem mark : f q = none := (h.trace.marks q (List.mem_append_left _ h.prim.input)).mpr (by simp)

end RepeatFace

end KnuthNet
