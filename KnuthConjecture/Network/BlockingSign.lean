import KnuthConjecture.Network.PrivatePairCut

set_option autoImplicit false

/-! # The blocking sign and the complementary shift

A repeated primary with an AND port and either operand of an AND
on two primaries give an exact four-unit restriction. The bias fixes
the blocking sign. There is a shift flipping every other real sign.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {i j : Nat} {b c : Bool}

structure BlockingSign (σ : State145) (i : Nat) (b : Bool) : Prop where
  real : i ∈ σ.Re
  bias_eq : (bias σ + signZ b) % 3 = 0
  flip : ∃ z, Shift σ z ∧ z i = false ∧ ∀ t ∈ σ.Re, t ≠ i → z t = true

theorem BlockingSign.unique (h : BlockingSign σ i b) (h' : BlockingSign σ j c) : b = c := by
  have := h.bias_eq
  have := h'.bias_eq
  cases b <;> cases c <;> simp [signZ] at * <;> omega

theorem BlockingSign.nonzero (h : BlockingSign σ i b) : bias σ % 3 ≠ 0 := by
  have := h.bias_eq
  cases b <;> simp [signZ] at * <;> omega

theorem BlockingSign.pair (h : BlockingSign σ i b) (h' : BlockingSign σ j c) (ne : i ≠ j) :
    FlipPair σ i j := by
  obtain ⟨z,hz,zi,rz⟩ := h.flip
  obtain ⟨v,hv,vj,rv⟩ := h'.flip
  exact ⟨_,hz.add hv,by simp [xorDir,zi,rv i h.real ne],by simp [xorDir,vj,rz j h'.real ne.symm],
    fun t ht ni nj => by simp [xorDir,rz _ ht ni,rv _ ht nj]⟩

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q r p : Nat}
  {g t : Box} {b : Bool}

theorem ExactBlock.sign (h : ExactBlock σ τ n a q p b) (hf : TriangleFree τ) :
    BlockingSign σ (a q) (xor (σ.sign (a q)) b) := by
  have hb := h.aligned.balanced h.cut.clean hf
  obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 h.cut.clean) hb
  obtain ⟨hz',eq⟩ := h.cut.cut.shift.mp hz
  refine ⟨h.prim.real,?_,_,hz',eq,fun t ht hn => hf t ((h.cut.real t).mpr ⟨ht,hn⟩)⟩
  have hc : bias τ % 3 = (bias σ + wt37 σ.sign (a q) * signZ b) % 3 := by
    rw [h.chart]
    exact primary_coefficient h.fit.inst h.prim.real h.prim.pivot h.prim.odd b
  have : bias τ % 3 = 0 := hb.1
  cases b <;> cases hs : σ.sign (a q) <;> simp [wt37,hs,signZ] at hc ⊢ <;> omega

namespace RepeatedAnd

variable (h : RepeatedAnd σ τ n a q g p b)
include h

theorem no_four : ¬FourAt σ (a q) := by
  obtain ⟨m,hm,pack,hx,deg,hg⟩ := h.pack
  have mem : q ∈ m.X := hx.symm ▸ h.prim.input
  obtain ⟨η,s,d,h'⟩ := hm.repeated mem ((deg _ h.prim.input).trans h.twice)
    ((hg.mem h.conj).mpr h.gate) h.conj h.arg
  apply (primary_triangle h.inst h.free h.prim.real h'.prim.pivot h'.prim.odd d).mp
  rw [← h'.chart]
  exact h'.free_after pack

theorem sign : BlockingSign σ (a q) (xor (σ.sign (a q)) b) := by
  apply h.exact.sign
  rw [h.chart]
  exact (primary_triangle h.inst h.free h.prim.real h.prim.pivot h.prim.odd b).mpr h.no_four

theorem unique (ht : t ∈ n.G) (hc : t.conj = true) (hr : t.reads q) : t = g := by
  obtain ⟨d,hf⟩ := h.prim.blocking_side ht hc hr
  have other : RepeatedAnd σ (cut11 σ (input11 (a q)) p d) n a q t p d :=
    ⟨h.toMainCase,h.prim,h.twice,ht,hc,hr,rfl,hf⟩
  have e := Bool.xor_right_inj.mp (h.sign.unique other.sign)
  subst d
  rw [← h.chart] at hf
  obtain ⟨_,_,_,pr⟩ := h.project
  have fq := (pr.trace.marks q (List.mem_append_left _ h.prim.input)).mpr (by simp)
  exact h.internal pr _ ht (pr.trace.force _ ht (hr.marked fq) hf)

end RepeatedAnd

theorem MainCase.and_unique (h : MainCase σ n a) (hq : q ∈ n.X)
    (hg : g ∈ n.G) (cg : g.conj = true) (rg : g.reads q)
    (ht : t ∈ n.G) (ct : t.conj = true) (rt : t.reads q) : t = g := by
  have := h.degrees hq
  by_cases e : n.d q = 2
  · obtain ⟨_,_,_,ha⟩ := h.repeated hq e hg cg rg
    exact ha.unique ht ct rt
  exact (Net.private_reader hq (by omega) hg rg).2.only t ht rt

theorem MainCase.paired (h : MainCase σ n a) (hq : q ∈ n.X) (hr : r ∈ n.X)
    (ne : q ≠ r) (hg : g ∈ n.G) (hc : g.conj = true) (x : g.reads q) (y : g.reads r) :
    n.d q = n.d r ∧ ∃ τ p b, ExactBlock σ τ n a q p b ∧
      Fixed τ.Dom (n.port g.dst) ∧ TriangleFree τ := by
  have := h.degrees hq
  have := h.degrees hr
  by_cases eq : n.d q = 2
  · obtain ⟨τ,p,b,ha⟩ := h.repeated hq eq hg hc x
    refine ⟨eq.trans (ha.partner hr ne.symm y).symm,τ,p,b,ha.exact,ha.fixed,?_⟩
    rw [ha.chart]
    exact (primary_triangle h.inst h.free ha.prim.real ha.prim.pivot ha.prim.odd b).mpr ha.no_four
  have d : n.d r = 1 := by
    by_cases e : n.d r = 2
    · obtain ⟨_,_,_,ha⟩ := h.repeated hr e hg hc y
      exact (eq (ha.partner hq ne x)).elim
    omega
  obtain ⟨p,hp⟩ := h.reads.primary h.inst h.opt h.basic hq
  obtain ⟨b,hb⟩ := hp.blocking_side hg hc x
  have ha : PrivateAnd σ (cut11 σ (input11 (a q)) p b) n a q r g p b :=
    ⟨h,hp,hr,ne.symm,by omega,d,hg,hc,x,y,rfl,hb⟩
  exact ⟨by omega,_,_,_,ha.exact,hb,ha.free_after⟩

#print axioms MainCase.and_unique
#print axioms MainCase.paired

end KnuthNet
