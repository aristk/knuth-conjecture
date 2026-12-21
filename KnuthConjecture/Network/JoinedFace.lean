import KnuthConjecture.Network.SelectorForm

set_option autoImplicit false

/-! # The exact face after joining two private primary names -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e s : Nat} {C E : Box} {l : Net}

structure JoinedFace (σ τ : State145) (n m l k : Net) (a : Nat → Nat)
    (q r : Nat) (g : Box) (p : Nat) (b : Bool) (f : Wiring) : Prop extends AtAnd σ τ n a q g p b where
  other : r ∈ n.X
  ne : r ≠ q
  partner : g.reads r
  first : n.d q = 1
  second : n.d r = 1
  run : Runs σ.Dom (target σ) m
  normal : Basic m
  joined : Joined n m g q r
  one : m.d g.dst = 1
  trace : InputTrace τ.Dom (target τ) m l [g.dst] f
  zero : bonus f m.G m.o = 0
  eq : FaceNet τ k a
  inputs : k.X = l.X
  gates : k.G = l.G
  value : k.v = m.v
  degree_eq : ∀ i ∈ k.X, k.d i = l.d i

theorem AtAnd.join_face (h : AtAnd σ τ n a q g p b) (hq : n.d q = 1)
    (hr : r ∈ n.X) (ne : r ≠ q) (gr : g.reads r) (hd : n.d r = 1) :
    ∃ m l k f, JoinedFace σ τ n m l k a q r g p b f := by
  obtain ⟨m,run,basic,join⟩ := h.fit.run.join h.basic h.prim.input hr ne.symm hq hd
    h.gate h.arg gr
  have mem : g.dst ∈ m.X := by simp [join.inputs]
  have pos : 0 < m.d g.dst := List.count_pos_iff.mpr (basic.used _ mem)
  have := h.big
  have := h.price
  have := join.price
  have := h.slice.price
  have := h.slice.rank
  have on := (run.restrict h.face.sub.dom).target (sub_target h.fit.inst h.face.sub)
  have nc := nonconstant h.slice.clean (by omega)
  obtain ⟨l,f,tr⟩ := on.trace_inputs basic.live nc (M := [g.dst]) (by simp [mem])
    (by simp) (by simpa [Net.port,join.val] using h.fixed)
    (fun _ hm => (single_width basic g.dst _ hm).1)
  have old (t) (ht : t ∈ l.X) : t ∈ n.X ∧ t ≠ q ∧ t ≠ r ∧ t ≠ g.dst := by
    obtain ⟨hm,ne⟩ := mem_omit.mp (tr.inputs ▸ ht)
    have nt : t ≠ g.dst := by simpa using ne
    obtain ⟨hn,tq,tr⟩ := join.old hm nt
    exact ⟨hn,tq,tr,nt⟩
  have read : Reads τ l a := by
    intro i hi
    obtain ⟨hi,ne,_⟩ := old i hi
    rw [Net.port,tr.val,join.val]
    exact ⟨h.slice.clean.normal.realSub _ ((h.slice.real _).mpr ⟨h.read_real (List.mem_map_of_mem hi),
      fun e => ne (h.reads.injective h.opt h.varies hi h.prim.input e)⟩),
      (h.reads _ hi).2.restrict h.face.sub.dom⟩
  have hp := tr.price
  simp at hp
  have := h.due h.slice (read.fit (inst11_of_inst37 h.slice.clean) tr.run)
  have one : m.d g.dst = 1 := by omega
  have zero : bonus f m.G m.o = 0 := by omega
  have ho := h.exact h.slice read tr.run (by omega)
  obtain ⟨k,hk,hb,pk,hv,_,gl⟩ := ho.tidy_track nc tr.run.holds
  have hx := gl.inputs
  have he : FaceNet τ k a := ⟨h.slice.clean,by omega,hk,hb,by
    intro i hi;rw [Net.port,hv];exact read _ (hx ▸ hi),
    h.below.earlier (by omega),h.range_after h.slice⟩
  exact ⟨_,_,_,_,h,hr,ne,gr,hq,hd,run,basic,join,one,tr,zero,he,hx,gl.gates,hv.trans tr.val,
    fun _ e => gl.degree (List.mem_append_left _ e)⟩


namespace JoinedFace
variable (h : JoinedFace σ τ n m l k a q r g p b f)
include h

theorem input : g.dst ∈ m.X := by simp [h.joined.inputs]

theorem old (hx : x ∈ k.X) : x ∈ n.X ∧ x ≠ q ∧ x ≠ r ∧ x ≠ g.dst := by
  obtain ⟨hm,ne⟩ := mem_omit.mp (h.trace.inputs ▸ (h.inputs ▸ hx))
  have nx : x ≠ g.dst := by simpa using ne
  obtain ⟨hn,xq,xr⟩ := h.joined.old hm nx
  exact ⟨hn,xq,xr,nx⟩

end JoinedFace

/-- A private AND output used as an input of the remaining program.
Its other operand may be a primary, a row or a private gate. -/
structure GateSlice (σ τ : State145) (n m l k : Net) (a : Nat → Nat)
    (q : Nat) (g : Box) (p : Nat) (b : Bool) (f : Wiring) : Prop extends Equality σ n a where
  free : TriangleFree σ
  long : 4 < σ.Re.length
  prim : Primary σ n q (a q) p
  chart : τ = cut11 σ (input11 (a q)) p b
  slice : IsolatedCut σ τ (a q) (xor (σ.sign (a q)) b)
  face : Face σ τ (input11 (a q)) b
  run : Runs σ.Dom (target σ) m
  input : g.dst ∈ m.X
  external : g.dst ∉ m.R.flatten
  orig : ∀ ⦃C⦄, C ∈ m.G → C ∈ n.G
  val : m.v = n.v
  old : ∀ ⦃x⦄, x ∈ k.X → x ∈ n.X ∧ x ≠ g.dst
  one : m.d g.dst = 1
  trace : InputTrace τ.Dom (target τ) m l [g.dst] f
  zero : bonus f m.G m.o = 0
  eq : FaceNet τ k a
  inputs : k.X = l.X
  gates : k.G = l.G
  value : k.v = m.v
  degree_eq : ∀ i ∈ k.X, k.d i = l.d i

theorem JoinedFace.gateSlice (h : JoinedFace σ τ n m l k a q r g p b f) :
    GateSlice σ τ n m l k a q g p b f :=
  ⟨h.toEquality,h.free,h.long,h.prim,h.chart,h.slice,h.face,h.run,h.input,h.joined.external,
    fun _ e => h.joined.prog.mem_iff.mpr (List.mem_cons_of_mem _ e),h.joined.val,
    fun _ e => ⟨(h.old e).1,(h.old e).2.2.2⟩,h.one,h.trace,h.zero,h.eq,h.inputs,h.gates,h.value,h.degree_eq⟩

namespace GateSlice
variable (h : GateSlice σ τ n m l k a q g p b f)
include h

theorem varies : ¬Fixed σ.Dom (target σ) := nonconstant h.inst (by have := h.large;omega)

theorem member (hx : x ∈ m.X) (ne : x ≠ g.dst) : x ∈ k.X := by
  rw [h.inputs,h.trace.inputs]
  exact mem_omit.mpr ⟨hx,by simp [ne]⟩

theorem diff (C) (hc : C ∈ m.G) : C.a ≠ C.b := h.opt.different h.varies _ (h.orig hc)

theorem sign (c) (hc : c ∈ τ.Re) : τ.sign c = σ.sign c := by
  rw [h.chart] at hc ⊢
  exact primary_sign h.inst h.free h.prim.real h.prim.odd b hc

theorem mark : f g.dst = none :=
  (h.trace.marks _ (List.mem_append_left _ h.input)).mpr List.mem_cons_self

theorem unmarked (he : e ∈ m.U ++ ids m.G) (ef : f e = none) : e = g.dst := by
  rcases List.mem_append.mp he with he | he
  · exact List.mem_singleton.mp ((h.trace.marks _ he).mp ef)
  have ap : Apart [g.dst] m.G := fun _ hg a b =>
    h.diff _ hg ((List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm)
  exact (h.run.chain.no_internal h.trace.action ap
    (fun _ hu => (h.trace.marks _ hu).mp) h.zero _ he ef).elim

theorem passed (he : e ∈ m.U ++ ids m.G) (ef : f e = some x) (ne : e ≠ x) :
    ∃ C ∈ m.G, C.dst = e ∧ C.reads g.dst := by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨s,hs,eq⟩ : ∃ s ∈ m.R, (omitNames [g.dst] s).length = 2 := by
      obtain ⟨z,hz,hz'⟩ := h.trace.reduction
      apply Classical.byContradiction
      intro no
      have sub : e ∉ [g.dst] := fun e' => by rw [(h.trace.marks _ he).mpr e'] at ef;contradiction
      rw [hz' _ he sub] at ef
      exact ne (Option.some.inj ef ▸ (show e = z e from (hz.closed (fun i => i = e)
        (by intro l hl hh;obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl;exact (no ⟨_,hs,hh⟩).elim) e rfl).symm))
    have ew : omitNames [g.dst] s = s := List.filter_eq_self.mpr fun i hi => by
      have ne : i ≠ g.dst := fun e => h.external (List.mem_flatten.mpr ⟨_,hs,e ▸ hi⟩)
      simp [ne]
    rw [ew] at eq
    have := h.run.wide _ hs
    omega
  obtain ⟨C,hc,rfl⟩ := mem_ids.mp he
  refine ⟨_,hc,rfl,?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨a,b,ea,eb,_⟩ := h.trace.image h.run.chain h.diff h.zero hc no
  have act := h.trace.action _ hc
  rw [Box.step,ea,eb] at act
  exact ne (Option.some.inj (act.symm.trans ef))

end GateSlice
end KnuthNet
