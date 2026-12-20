import KnuthConjecture.Network.HighPair

set_option autoImplicit false

/-! # Equalizing the conditional triple

At a threefold primary, removing the two private rows and fixing
both of their outputs saves six. The remaining list has the same
relations on the surviving coordinates, so its balance lifts.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ ρ : State145} {W : List Nat} {u i j : Nat}

theorem EqualTriple.sub (he : EqualTriple σ ρ W u i j) (x) (hx : ρ.Dom x) : σ.Dom x :=
  ((he.dom x).mp hx).1

theorem EqualTriple.free (he : EqualTriple σ ρ W u i j) (hi : Inst37 ρ) (ht : TriangleFree σ)
    (hw : σ.Re.Perm (u::i::j::W)) : TriangleFree ρ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨t,c,d,hr⟩ := exists_triple hi hn
  have old (k) (hk : k ∈ ρ.Re) : k ∈ σ.Re := hw.mem_iff.mpr (by rw [he.real] at hk; simp [hk])
  have hu := hr.real _ List.mem_cons_self
  obtain ⟨p,hp,ne⟩ := ht _ (old _ hr.pair.left) _ (old _ hr.pair.right) _ (old _ hu)
  obtain ⟨w,hs,eq⟩ := he.extend _ (generator σ hp)
  have e := hr.pair.dir (coordinateEvaluation_boolLinear _) hs
  unfold input11 at e
  rw [← he.real] at eq
  rw [eq _ hr.pair.left,eq _ hr.pair.right,eq _ hu] at e
  exact ne e

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m k : Net} {a : Nat → Nat} {q p l r u i j : Nat}
  {W : List Nat} {b : Bool}

namespace HighPair

variable (h : HighPair σ τ n m a q p l r u i j b W)
include h

theorem on_section (he : EqualTriple σ ρ W u (a i) (a j)) :
    Runs ρ.Dom (target ρ) m ∧ ∀ t ∈ [l,r], Fixed ρ.Dom (m.port t) := by
  obtain ⟨hl,hr⟩ := Face.product h.face h.direct he
  have read (t) (ht : t ∈ n.X) := (h.reads t ht).2.restrict he.sub
  have same := read q h.prim.input
  refine ⟨(h.run.restrict he.sub).target (Same.of_eq he.answer),?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact (h.first_wire.restrict he.sub).fixed (same.trans (hl.symm.trans (read _ h.left).symm))
  obtain rfl := List.mem_singleton.mp ht
  exact (h.second_wire.restrict he.sub).fixed (same.trans (hr.symm.trans (read _ h.right).symm))

theorem readings (he : EqualTriple σ ρ W u (a i) (a j))
    (hx : k.X = omitNames [l,r] m.X) (hv : k.v = m.v) : Reads ρ k a := by
  intro t ht
  rw [hx] at ht
  obtain ⟨ht,hn⟩ := mem_omit.mp ht
  simp at hn
  refine ⟨he.clean.normal.realSub _ (by rw [he.real]; exact h.real _ ht hn.1 hn.2),?_⟩
  rw [Net.port,hv,h.val]
  exact (h.reads _ (h.rest _ ht hn.1 hn.2).1).2.restrict he.sub

theorem tight (he : EqualTriple σ ρ W u (a i) (a j)) :
    m.d l = 1 ∧ m.d r = 1 ∧ Balanced ρ := by
  have := h.big
  have := he.price
  have := he.rank
  have := h.price
  have := h.cost
  have ne : l ≠ r := by have := h.dist; simp at this; exact this.2
  obtain ⟨run,fix⟩ := h.on_section he
  obtain ⟨k,hk,hx,hv,hp⟩ := run.remove_inputs h.tidy (nonconstant he.clean (by omega))
    (M := [l,r]) (by simp [h.first,h.second]) (by simp [ne]) fix
  have fit := (h.readings he hx hv).fit (inst11_of_inst37 he.clean) hk
  have := h.lowerIH.large fit (by omega) (by omega)
  have : 0 < m.d l := List.count_pos_iff.mpr (h.tidy.used _ h.first)
  have : 0 < m.d r := List.count_pos_iff.mpr (h.tidy.used _ h.second)
  simp at hp
  refine ⟨by omega,by omega,?_⟩
  apply Classical.byContradiction
  intro hn
  have := h.below.sharp ρ he.clean (by omega) (by omega) (he.free he.clean h.free h.perm) hn k fit
  omega

theorem balanced : Balanced σ := by
  obtain ⟨ρ,he⟩ := h.equalize
  have hb := (h.tight he).2.2
  obtain ⟨z,hz,hf⟩ := balanced_flip (inst11_of_inst37 he.clean) hb
  obtain ⟨hl,hr⟩ := Face.product h.face h.direct he
  have hu : z (a q) = true := hf _ (by rw [he.real]; exact h.main)
  have hi := (hl.shift hz).trans hu
  have hj := (hr.shift hz).trans hu
  have ho : z u = true := by
    have e := h.direct.rel
    have hh := h.face.frequency (h.face.old _ e.pair.left) (h.face.old _ e.pair.right)
      (h.face.old _ (e.real _ List.mem_cons_self))
      (fun _ hw => e.pair.dir (coordinateEvaluation_boolLinear _) hw) (Shift.lift hz he.sub)
    simpa [hi,hj,input11,hu] using hh.symm
  have bias0 : bias ρ % 3 = 0 := hb.1
  apply balanced_of_shift h.fit.inst (he.constant.symm.trans bias0) (Shift.lift hz he.sub)
  intro t ht
  have hh := h.perm.mem_iff.mp ht
  simp only [List.mem_cons] at hh
  rcases hh with rfl | rfl | rfl | hw
  · exact ho
  · exact hi
  · exact hj
  exact hf _ (by rw [he.real]; exact hw)

end HighPair

theorem HighRead.balanced (h : HighRead σ n a q p) (hp : Packed n) : Balanced σ := by
  obtain ⟨_,_,_,_,_,_,_,hh⟩ := h.pair hp false
  exact hh.balanced

#print axioms HighRead.balanced

end KnuthNet
