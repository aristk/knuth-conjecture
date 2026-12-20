import KnuthConjecture.Network.CubeSchedule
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
    have diff : ∀ c : Bool, xor (xor c ((column 0).testBit 0)) (xor c ((column 0).testBit 31)) ≠
        false := by decide +kernel
    exact diff d hu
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
  obtain ⟨m,run,hx,hy,hr,hp,hv,hd,ha⟩ := h.fit.run.expose_and h.basic.normal
    (h.opt.no_pair nc h.basic.normal) (by
      have := h.fit.run.beta h.basic; unfold Net.surplus at hp; omega)
  have ho : Opt σ.Dom (target σ) (Input σ) m := by
    refine ⟨run,⟨?_⟩,fun t ht hs => Nat.le_trans (Nat.le_of_eq hp) (h.opt.low t ht hs)⟩
    intro i hi
    rw [hx] at hi
    change ∃ t, Input σ t ∧ Same σ.Dom (m.port i) t
    rw [hv i hi]
    exact h.opt.src.input i hi
  have basic : Basic m := ⟨⟨by simp [hr],run.wide,ho.paid,by simp [hy]⟩,ho.used,ho.live⟩
  refine ⟨m,⟨h.inst,h.large,by rw [hp,h.price],ho,basic,?_,h.lowerIH,h.rankIH⟩,hy,ha,?_⟩
  · intro i hi
    rw [hx] at hi
    rw [hv i hi]
    exact h.reads _ hi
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

theorem independent_table (hn : ¬Symmetry σ n a) (hb : Balanced σ)
    (hd : σ.Re.length = σ.Fp.length) (hu : U.Perm n.X)
    (hl : L.length = σ.Re.length) (hc : column 0 ∈ L) :
    ∃ (e : Samples σ.Dom (target σ) (goal false L)), ∃ f, Displays e n.v n.X f ∧
      U.map f = L ∧ Failed e n.v n.G := by
  have hp := (hu.map a).trans (h.all_signs hd)
  obtain ⟨f,hf⟩ := Six.label_list (hp.nodup_iff.mpr h.inst.normal.Renodup)
    (hp.length_eq.trans hl.symm)
  have eq : L.Perm (σ.Re.map f) := hf ▸ hp.map f
  have nc : Oriented σ false false := hb.1
  have free := h.free (by have := h.read_count; have := h.span.length; omega)
  obtain ⟨e,he⟩ := nc.table h.fit.inst f eq (by
    intro k _
    obtain ⟨x,hx,hx'⟩ := free.oriented false (fun j => (f j).testBit k)
    exact ⟨x,hx,fun i hi => hx' _ ((h.all_signs hd).mem_iff.mpr hi)⟩)
  refine ⟨e,f ∘ a,fun i hi => ?_,by rw [← List.map_map,hf],h.failed hn he eq hc⟩
  exact (he _ (real_of_mem h.inst (h.reads _ hi).1)).same (h.reads i hi).2

end Equality

#print axioms Equality.independent_table

end KnuthNet
