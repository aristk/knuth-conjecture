import KnuthConjecture.Network.Obstruction

set_option autoImplicit false

/-! # Balanced exact primary cuts produce a mounted triangle -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

structure AtAnd (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat)
    (g : Box) (p : Nat) (b : Bool) : Prop extends Obstructed σ n a where
  prim : Primary σ n q (a q) p
  gate : g ∈ n.G
  conj : g.conj = true
  arg : g.reads q
  chart : τ = cut11 σ (input11 (a q)) p b
  fixed : Fixed τ.Dom (n.port g.dst)

theorem Obstructed.block (h : Obstructed σ n a) (hq : q ∈ n.X)
    (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads q) :
    ∃ τ p b, AtAnd σ τ n a q g p b := by
  obtain ⟨p,hp⟩ := h.reads.primary h.inst h.opt h.basic hq
  obtain ⟨b,hb⟩ := hp.blocking_side hg hc hr
  exact ⟨_,_,_,h,hp,hg,hc,hr,rfl,hb⟩

namespace AtAnd
variable (h : AtAnd σ τ n a q g p b)
include h

theorem slice : IsolatedCut σ τ (a q) (xor (σ.sign (a q)) b) := by
  rw [h.chart]
  exact h.cut h.prim b

theorem face : Face σ τ (input11 (a q)) b := by
  have := h.slice.clean
  rw [h.chart] at this ⊢
  exact Face.cut h.inst h.free (coordinateEvaluation_boolLinear _) h.prim.pivot h.prim.odd this

theorem coefficient :
    bias τ % 3 = signZ (xor (σ.sign (a q)) b) % 3 := by
  have hc : bias τ % 3 = (bias σ + wt37 σ.sign (a q) * signZ b) % 3 := by
    rw [h.chart]
    exact primary_coefficient h.fit.inst h.prim.real h.prim.pivot h.prim.odd b
  rw [hc]
  have zero : bias σ % 3 = 0 := h.balanced.1
  cases b <;> cases hs : σ.sign (a q) <;> simp [wt37,hs,signZ] <;> omega

theorem mounted (he : FaceNet τ k a) :
    Aligned τ ∧ Ports τ k a ∧ ∃ u i j, Mounted τ k a u i j := by
  have ht : ¬TriangleFree τ := by
    intro ht
    rcases he.range with hl | ⟨hd,hm,hn⟩
    · have eq : Equality τ k a := ⟨he.inst,by omega,he.price,he.opt,he.basic,he.reads,
        he.below.lower,he.below.lower.fullRank⟩
      have ha := h.below.balance _ h.slice.clean (Nat.le_of_eq h.slice.rank) _ _ eq
      have z : bias τ % 3 = 0 := (ha.balanced he.inst ht).1
      rw [h.coefficient] at z
      cases heq : xor (σ.sign (a q)) b <;> simp [signZ,heq] at z
    obtain ⟨_,u,i,j,hm'⟩ := he.tiny hd hm hn
    exact hm'.direct.rel.not_isolated (isolated_of_free ht (hm'.direct.rel.real _ List.mem_cons_self))
  obtain ⟨hl,ports⟩ := he.classify ht
  obtain ⟨u,i,j,hr⟩ := exists_triple he.inst ht
  obtain ⟨t,x,y,hm,_⟩ := ports u (hr.real _ List.mem_cons_self) hr.not_isolated
  exact ⟨hl,ports,t,x,y,hm⟩

theorem trace : ∃ m f, InputTrace τ.Dom (target τ) n m [q] f ∧ Reads τ m a ∧
    f g.dst = none ∧ (n.d q + bonus f n.G n.o ≤ 3) := by
  have := h.big
  have := h.slice.price
  have := h.price
  have sub := h.face.sub
  have run := (h.fit.sub sub).run
  have hq := h.prim.input
  have fixed : Fixed τ.Dom (n.port q) := by rw [h.chart]; exact h.prim.fixed b
  obtain ⟨m,f,tr⟩ := run.trace_inputs h.basic.live (nonconstant h.slice.clean (by omega))
    (M := [q]) (by simp [hq]) (by simp) (by simpa) (fun _ hm => (single_width h.basic q _ hm).1)
  have read : Reads τ m a := by
    intro i hi
    rw [tr.inputs] at hi
    obtain ⟨hi,hn⟩ := mem_omit.mp hi
    refine ⟨h.slice.clean.normal.realSub _ ((h.slice.real _).mpr ⟨h.read_real (List.mem_map_of_mem hi),
      fun e => hn (List.mem_singleton.mpr (h.reads.injective h.opt h.varies hi hq e))⟩),?_⟩
    rw [Net.port,tr.val]
    exact (h.reads _ hi).2.restrict sub.dom
  have hm := (tr.marks q (List.mem_append_left _ hq)).mpr (by simp)
  have pr := tr.price
  simp at pr
  have := h.due h.slice (read.fit (inst11_of_inst37 h.slice.clean) tr.run)
  exact ⟨_,_,tr,read,tr.force g h.gate (h.arg.marked hm) h.fixed,by omega⟩

theorem degree : n.d q = 1 ∨ n.d q = 2 := by
  obtain ⟨m,f,tr,_,fg,hb⟩ := h.trace
  have : 0 < n.d q := List.count_pos_iff.mpr (h.basic.used _ h.prim.input)
  by_cases e : n.d q = 1
  · exact .inl e
  have bl := h.opt.solo_block h.varies (List.mem_append_left _ h.prim.input) tr.action
    (by intro i hi; rw [tr.marks _ hi]; simp) (by omega) h.gate fg
  have := bonus.block h.gate bl.1 n.o
  omega

end AtAnd

end KnuthNet
