import KnuthConjecture.Network.SingleContact

set_option autoImplicit false

/-! # A triangle containing a primary name -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {W : List Nat} {u q s i j : Nat}
  {f : Wiring}

structure ReadTriangle (σ : State145) (n : Net) (a : Nat → Nat) (W : List Nat) (u q s : Nat) :
    Prop extends Equality σ n a where
  big : 20 ≤ phi11 σ
  index4 : σ.Re.length + 4 ≤ 2 * σ.Fp.length
  left : q ∈ n.X
  right : s ∈ n.X
  sep : SeparateTriangle σ (a q) (a s) u
  perm : σ.Re.Perm (u::a q::a s::W)

theorem Equality.read_triangle (h : Equality σ n a) (hp : 20 ≤ phi11 σ)
    (hk : σ.Re.length + 4 ≤ 2 * σ.Fp.length) (hq : q ∈ n.X) (hr : Relates σ [a q,i,j]) :
    ∃ W u s, ReadTriangle σ n a W u q s := by
  obtain ⟨_,prim⟩ := h.reads.primary h.inst h.opt h.basic hq
  obtain ⟨_,_,_,hh⟩ := h.one_pair prim (by omega) (.inl hp) hr.pair
  obtain ⟨s,hs,u,hp'⟩ : ∃ s ∈ n.X, ∃ u, PairAt σ (input11 (a q)) (a s) u := by
    rcases hh with ⟨hi,_⟩ | ⟨hj,_⟩
    · obtain ⟨_,hs,rfl⟩ := List.mem_map.mp hi
      exact ⟨_,hs,_,hr.pair⟩
    obtain ⟨_,hs,rfl⟩ := List.mem_map.mp hj
    exact ⟨_,hs,_,hr.pair.swap⟩
  have sep := (h.separate (by omega) (.inl hp) (List.mem_map_of_mem hq)
    (List.mem_map_of_mem hs) hp').2
  obtain ⟨W,hw⟩ := (sep.reverse.swap.pair.relates h.inst sep.pair.right).remainder
  exact ⟨_,_,_,h,hp,hk,hq,hs,sep,hw⟩

/-- The trace before and the equality after tidying the rows. -/
structure Projected (τ : State145) (n m k : Net) (a : Nat → Nat) (q : Nat) (f : Wiring) : Prop where
  trace : InputTrace τ.Dom (target τ) n m [q] f
  zero : bonus f n.G n.o = 0
  opt : Opt τ.Dom (target τ) (Input τ) m
  eq : Equality τ k a
  inputs : k.X = m.X
  value : k.v = m.v
  gates : k.G = m.G
  output : k.o = m.o
  degree : ∀ i ∈ k.X, k.d i = m.d i

theorem Below.project (ih : Below Lower σ) (ir : Below FullRank σ)
    (hq : q ∈ n.X) (hb : Basic n) (run : Runs τ.Dom (target τ) n)
    (ht : Inst37 τ) (hp : 16 ≤ phi11 τ) (hr : τ.Fp.length < σ.Fp.length)
    (hd : (n.price : Int) + 6 ≤ phi11 τ + n.d q + 1)
    (fixed : Fixed τ.Dom (n.port q))
    (other : ∀ i ∈ n.X, i ≠ q → a i ∈ τ.Re ∧ Same τ.Dom (n.port i) (coord (a i))) :
    ∃ m k f, Projected τ n m k a q f := by
  have nc := nonconstant ht (by omega)
  obtain ⟨m,f,proj⟩ := run.trace_inputs hb.live nc (M := [q]) (by simp [hq])
    (by simp) (by simpa) (fun _ hm => (single_width hb q _ hm).1)
  have read : Reads τ m a := by
    intro i hi
    rw [proj.inputs] at hi
    obtain ⟨hi,hn⟩ := mem_omit.mp hi
    obtain ⟨hm,he⟩ := other _ hi (by simpa using hn)
    refine ⟨ht.normal.realSub _ hm,?_⟩
    rw [Net.port,proj.val]
    exact he
  have hp' := proj.price
  simp at hp'
  have fit := read.fit (inst11_of_inst37 ht) proj.run
  have := ih.large fit (by omega) (by omega)
  have ho := ih.same fit (by omega) (by omega) (by omega)
  obtain ⟨k,hk,hb,pk,hx,hv,hg,he,_,hc⟩ := ho.tidy_with nc proj.run.holds
  refine ⟨m,k,f,proj,by omega,ho,⟨ht,by omega,by omega,hk,hb,?_,
    fun _ hi hl => ih _ hi (by omega),fun _ hi hl => ir _ hi (by omega)⟩,hx,hv,hg,he,?_⟩
  · intro i hi
    rw [Net.port,hv]
    exact read _ (hx ▸ hi)
  intro i hi
  have hm : i ∈ m.X := hx ▸ hi
  rw [k.degree (List.mem_append_left _ hi),m.degree (List.mem_append_left _ hm),hc i hm,hg,he]

theorem Equality.project_one (h : Equality σ n a) (hq : q ∈ n.X)
    (ht : Inst37 τ) (hp : 16 ≤ phi11 τ) (hr : τ.Fp.length < σ.Fp.length)
    (hd : phi11 σ ≤ phi11 τ + n.d q + 1)
    (sub : ∀ x, τ.Dom x → σ.Dom x) (ans : ∀ x, τ.Dom x → target τ x = target σ x)
    (fixed : Fixed τ.Dom (n.port q)) (other : ∀ i ∈ n.X, i ≠ q → a i ∈ τ.Re) :
    ∃ m k f, Projected τ n m k a q f := by
  have run := (h.opt.run.restrict sub).target (Same.of_eq (fun _ hx => ans _ hx))
  have := h.price
  exact h.lowerIH.project h.rankIH hq h.basic run ht hp hr (by omega) fixed
    fun _ hi hn => ⟨other _ hi hn,(h.reads _ hi).2.restrict sub⟩

namespace ReadTriangle

variable (h : ReadTriangle σ n a W u q s)
include h

theorem swap : ReadTriangle σ n a W u s q :=
  ⟨h.toEquality,h.big,h.index4,h.right,h.left,h.sep.swap,
    h.perm.trans ((List.Perm.swap _ _ _).cons _)⟩

theorem ne : s ≠ q := fun e => h.sep.pair.primary_ne h.inst (congrArg a e)

theorem once : n.d q = 1 := by
  obtain ⟨_,prim⟩ := h.reads.primary h.inst h.opt h.basic h.left
  obtain ⟨_,he,_⟩ := h.one_pair prim (by have := h.big; omega) (.inl h.big) h.sep.pair
  exact he.once

theorem unread : u ∉ n.X.map a :=
  (h.separate (by have := h.big; omega) (.inl h.big) (List.mem_map_of_mem h.left)
    (List.mem_map_of_mem h.right) h.sep.pair).1

theorem merge : ∃ τ, Merged σ τ W u (a q) (a s) :=
  h.sep.merge h.inst (by have := h.big; omega) h.perm

theorem rest (i) (hi : i ∈ n.X) (hn : i ≠ q) : a i ∈ a s :: W := by
  have hm := h.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hi))
  have ne : a i ≠ a q := fun e =>
    hn (h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) hi h.left e)
  exact (List.mem_cons.mp ((List.mem_cons.mp hm).resolve_left (fun e => h.unread
    (List.mem_map.mpr ⟨_,hi,e⟩)))).resolve_left ne

theorem project (hs : Merged σ τ W u (a q) (a s)) :
    ∃ m k f, Projected τ n m k a q f := by
  have hp := h.big
  have ht := hs.price
  have hr := hs.rank
  have fixed : Fixed τ.Dom (n.port q) := by
    apply ((h.reads q h.left).2.restrict hs.cut.sub).fixed
    refine ⟨τ.x0 (a q),fun x hx => (signBit_eq σ (a q)).mp ?_⟩
    exact ((hs.cut _).mp hx).2.trans ((hs.cut _).mp (base τ)).2.symm
  exact h.project_one h.left hs.clean (by omega) (by omega) (by rw [h.once]; omega)
    hs.cut.sub (fun _ hx => hs.answer hx) fixed fun _ hi hn => by rw [hs.real]; exact h.rest _ hi hn

theorem smaller_index (hs : Merged σ τ W u (a q) (a s)) : τ.Re.length + 4 ≤ 2 * τ.Fp.length := by
  have hh := h.index4
  rw [h.perm.length_eq] at hh
  rw [hs.real]
  have := hs.rank
  simp only [List.length_cons] at *
  omega

end ReadTriangle

#print axioms ReadTriangle.project

end KnuthNet
