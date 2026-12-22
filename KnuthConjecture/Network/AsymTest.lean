import KnuthConjecture.Network.CubeLabels
import KnuthConjecture.Network.EarlyXor
import KnuthConjecture.Network.VariationRules
import KnuthConjecture.Network.SoloAnd

set_option autoImplicit false

/-! # Testing asymmetry on two distinct sample rows -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch TableSearch.Variation KnuthEquality

variable {σ : State145} {n m : Net} {a f : Nat → Nat} {U L : List Nat} {t : Nat}
  {e : Samples σ.Dom (target σ) t}

namespace Equality

variable (h : Equality σ n a)
include h

theorem read_subset : n.X.map a ⊆ σ.Re := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  exact real_of_mem h.inst (h.reads _ hj).1

theorem read_count : n.X.length ≤ σ.Re.length := by
  have nc := nonconstant h.inst (by have := h.large; omega)
  simpa using nodup_length_le145 _ _ (h.reads.nd h.opt nc) h.read_subset

theorem all_signs (hd : σ.Re.length = σ.Fp.length) : (n.X.map a).Perm σ.Re := by
  have nc := nonconstant h.inst (by have := h.large; omega)
  exact perm_of_nodup_subset145 _ _ (h.reads.nd h.opt nc) h.read_subset
    (by rw [List.length_map,hd]; exact h.span.length)

set_option exponentiation.threshold 2048 in
theorem failed (hn : ¬Symmetry σ n a) (he : ∀ i ∈ σ.Re, Shows e (coord i) (f i))
    (hf : L.Perm (σ.Re.map f)) (hc : column 0 ∈ L) : Failed e n.v n.G := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp (hf.mem_iff.mp hc)
  let x := e.row 0
  let y := e.row 31
  have hx : σ.Dom x := e.valid _
  have hy : σ.Dom y := e.valid _
  have ne : xorDir x y ≠ fun _ => false := by
    intro hz
    obtain ⟨d,hd⟩ := he i hi
    have hu := congrFun hz i
    change xor (coord i (e.row 0)) (coord i (e.row 31)) = false at hu
    rw [hd _ (by decide),hd _ (by decide),eq] at hu
    -- The common phase cancels. Column zero changes on complementary rows.
    rw [xor_exchange, Bool.xor_self, Bool.false_xor] at hu
    have left : (column 0).testBit 0 = false := by rfl
    have right : (column 0).testBit 31 = true := by rfl
    rw [left, right, Bool.false_xor] at hu
    contradiction
  apply Classical.byContradiction
  intro no
  apply hn
  refine ⟨_,difference_direction hx hy,ne,_,h.fit.run.labels hx hy ?_,?_⟩
  · intro g hg hg'
    exact ⟨Classical.byContradiction (fun he => no ⟨g,hg,hg',.inl he⟩),
      Classical.byContradiction (fun he => no ⟨g,hg,hg',.inr he⟩)⟩
  intro j hj
  exact (h.reads _ hj).2.diff hx hy

theorem ordinary (empty : n.Y = []) :
    Active σ.Dom (target σ) n.X n.G n.v n.o ∧ n.R = [] ∧ n.gates = n.G.length := by
  have nc := nonconstant h.inst (by have := h.large; omega)
  have hl := h.fit.run.lin.square.size
  rw [empty,List.length_nil] at hl
  have hr := List.eq_nil_of_length_eq_zero hl
  refine ⟨⟨by simpa [Net.U,empty] using h.fit.run.chain,h.fit.run.sound,h.fit.run.result,
    h.basic.live,?_,h.fit.run.lin.inputs,h.opt.different nc⟩,hr,by simp [Net.gates,hr]⟩
  intro i hi
  have hu := h.opt.used i hi
  simpa [Net.L,hr,Net.P,mem_ports,Net.U,empty,hi] using hu

theorem expose_small (hp : n.surplus ≤ 3) :
    ∃ m, Equality σ m a ∧ m.Y = [] ∧ SameAnd n m ∧ (AndPorts n → AndPorts m) := by
  have nc := nonconstant h.inst (by have := h.large; omega)
  obtain ⟨m,ho,basic,read,hp,hy,ha,hx,hd⟩ := h.opt.expose_small h.basic h.reads nc hp
  refine ⟨m,⟨h.inst,h.large,by rw [hp,h.price],ho,basic,read,h.lowerIH,h.rankIH⟩,hy,ha,?_⟩
  intro hs g hg hc i hi hgi
  obtain ⟨d,only⟩ := hs _ ((ha.mem hc).mp hg) hc i (hx ▸ hi) hgi
  exact ⟨(hd _ (hx ▸ hi)).trans d,fun _ e => only _ (hx ▸ e)⟩

theorem peel_small :
    ∃ m, Equality σ m a ∧ SameAnd n m ∧ (m.Y = [] ∨
      4 ≤ m.R.length ∧ (places m.X m.R).length + 2 * m.R.length < m.R.flatten.length) := by
  have nc := nonconstant h.inst (by have := h.large; omega)
  obtain ⟨m,ho,hb,hx,he,hv,ha,hy⟩ := h.opt.peel h.basic nc
  refine ⟨m,⟨h.inst,h.large,by rw [he,h.price],ho,hb,?_,h.lowerIH,h.rankIH⟩,ha,hy⟩
  intro i hi
  rw [hx] at hi
  rw [hv i hi]
  exact h.reads _ hi

end Equality

#print axioms Equality.peel_small

end KnuthNet
