import KnuthConjecture.Network.TriangleContact
import KnuthConjecture.Network.SoloDeletion

set_option autoImplicit false

/-! # Exact restrictions at the two read names of a direct triangle -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ η : State145} {n m : Net} {a : Nat → Nat} {W : List Nat}
  {i j u : Nat} {b : Bool} {f : Wiring}

theorem Reads.fit (ha : Reads σ n a) (hi : Inst11 σ) (hr : Runs σ.Dom (target σ) n) :
    Fit σ n := ⟨hi,hr,fun i hm => atom_iff.mpr (.inr ⟨_,ha i hm⟩)⟩

structure DirectRead (σ : State145) (n : Net) (a : Nat → Nat) (W : List Nat)
    (u i j : Nat) : Prop extends Equality σ n a where
  big : 18 ≤ phi11 σ
  index : σ.Re.length + 4 ≤ 2 * σ.Fp.length
  left : i ∈ n.X
  right : j ∈ n.X
  direct : Direct σ u (a i) (a j)
  perm : σ.Re.Perm (u :: a i :: a j :: W)

namespace DirectRead

variable (h : DirectRead σ n a W u i j)
include h

theorem swap : DirectRead σ n a W u j i :=
  ⟨h.toEquality,h.big,h.index,h.right,h.left,h.direct.swap,h.perm.trans ((List.Perm.swap _ _ _).cons _)⟩

theorem ne : i ≠ j := fun e => h.direct.mobile.distinct.2.2 (congrArg a e)

theorem once : n.d i = 1 :=
  (h.direct_once (by have := h.big; omega) h.left h.right h.direct).1

theorem unread : u ∉ n.X.map a :=
  (h.direct_once (by have := h.big; omega) h.left h.right h.direct).2

theorem rest (t) (ht : t ∈ n.X) (hn : t ≠ i) : a t ∈ a j :: W := by
  have hh := h.perm.mem_iff.mp (real_of_mem h.inst (h.reads _ ht).1)
  have he : a t ≠ a i := fun e =>
    hn (h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) ht h.left e)
  exact (List.mem_cons.mp ((List.mem_cons.mp hh).resolve_left (fun e => h.unread
    (List.mem_map.mpr ⟨_,ht,e⟩)))).resolve_left he

theorem fixed (hs : Slice σ τ W u (a i) (a j) b) : Fixed τ.Dom (n.port i) := by
  apply ((h.reads i h.left).2.restrict hs.view.sub).fixed
  refine ⟨xor (σ.sign (a i)) b,fun x hx => ?_⟩
  rw [← ((hs.dom _).mp hx).2]
  simp [coord,signBit,xorDir]

theorem reads_after (hs : Slice σ τ W u (a i) (a j) b)
    (hx : m.X = omitNames [i] n.X) (hv : m.v = n.v) : Reads τ m a := by
  intro t ht
  rw [hx] at ht
  obtain ⟨ht,hn⟩ := mem_omit.mp ht
  refine ⟨hs.clean.normal.realSub _ (by rw [hs.real]; exact h.rest _ ht (by simpa using hn)),?_⟩
  rw [Net.port,hv]
  exact (h.reads _ ht).2.restrict hs.view.sub

theorem transfer (hs : Slice σ τ W u (a i) (a j) (triple σ u (a i) (a j))) :
    ∃ m f, InputTrace τ.Dom (target τ) n m [i] f ∧ Opt τ.Dom (target τ) (Input τ) m ∧
      m.price + 2 = n.price ∧ bonus f n.G n.o = 0 := by
  have hp := h.big
  have ht := hs.price
  have hr := hs.rank
  have run := (h.opt.run.restrict hs.view.sub).target
    (Same.of_eq (fun _ hx => hs.answer h.inst h.direct.rel h.perm hx))
  obtain ⟨m,f,proj⟩ := run.trace_inputs h.basic.live (nonconstant hs.clean (by omega))
    (M := [i]) (by simp [h.left]) (by simp) (by simpa using h.fixed hs)
    (fun _ hm => (single_width h.basic i _ hm).1)
  have hp' := proj.price
  simp [h.once] at hp'
  have fit := (h.reads_after hs proj.inputs proj.val).fit (inst11_of_inst37 hs.clean) proj.run
  have := h.lowerIH.large fit (by omega) (by omega)
  have := h.price
  exact ⟨m,f,proj,h.lowerIH.same fit (by omega) (by omega) (by omega),by omega,by omega⟩

theorem smaller (hs : Slice σ τ W u (a i) (a j) (triple σ u (a i) (a j))) :
    ∃ m, Equality τ m a ∧ m.X = omitNames [i] n.X ∧ m.v = n.v := by
  obtain ⟨m,_,proj,ho,hv,_⟩ := h.transfer hs
  have hp := h.big
  have ht := hs.price
  have hr := hs.rank
  obtain ⟨k,hk,hb,he,hx,hw⟩ := ho.basic_same (nonconstant hs.clean (by omega))
  have read := h.reads_after hs (hx.trans proj.inputs) (hw.trans proj.val)
  have := h.price
  exact ⟨k,⟨hs.clean,by omega,by omega,hk,hb,read,
    fun _ hi hl => h.lowerIH _ hi (by omega),fun _ hi hl => h.rankIH _ hi (by omega)⟩,
    hx.trans proj.inputs,hw.trans proj.val⟩

/-- At a linear read, a single graph serves on both sides. The other
    primary is still private after the contraction and normalization. -/
theorem twin (hs : Slice σ τ W u (a i) (a j) (triple σ u (a i) (a j)))
    (ht : Slice σ η W u (a i) (a j) (!triple σ u (a i) (a j)))
    (hl : ¬AndInput n i) :
    ∃ m, Opt τ.Dom (target τ) (Input τ) m ∧ Basic m ∧ Reads τ m a ∧
      Runs η.Dom (target σ) m ∧ m.X = omitNames [i] n.X ∧ m.v = n.v ∧
      m.price + 2 = n.price ∧ j ∈ m.X ∧ m.d j = 1 := by
  have hp := h.big
  obtain ⟨m,f,proj,ho,hv,he⟩ := h.transfer hs
  have diff := h.opt.different (nonconstant h.inst (by omega))
  have twin := proj.twin (h.opt.run.restrict ht.view.sub) diff he (h.fixed ht) hl
  have hj : j ∈ m.X := by
    rw [proj.inputs]
    exact mem_omit.mpr ⟨h.right,by simp [Ne.symm h.ne]⟩
  have nc := h.no_contact (by omega) (by have := h.index; omega) h.left h.right h.direct hl
  have hd := proj.degree_le h.opt.run.chain h.basic diff he hj nc
  have hh := hs.price
  obtain ⟨k,hk,hb,price,hx,hw,hg,hr,ha,hc⟩ := ho.tidy_with (nonconstant hs.clean (by omega)) twin.holds
  have hj' : j ∈ k.X := hx.symm ▸ hj
  refine ⟨k,hk,hb,h.reads_after hs (hx.trans proj.inputs) (hw.trans proj.val),
    ⟨hk.run.lin,ha,hk.run.wide,hk.run.chain,?_,?_⟩,
    hx.trans proj.inputs,hw.trans proj.val,by omega,hj',?_⟩
  · rw [hw,hg]; exact twin.sound
  · rw [Net.port,hw,hr]; exact twin.result
  have pos : 0 < k.d j := List.count_pos_iff.mpr (hb.used _ hj')
  have eq : k.d j = m.d j := by
    rw [k.degree (List.mem_append_left _ hj'),m.degree (List.mem_append_left _ hj),hc _ hj,hg,hr]
  have := h.swap.once
  omega

end DirectRead

#print axioms DirectRead.twin

end KnuthNet
