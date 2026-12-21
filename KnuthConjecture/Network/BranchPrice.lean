import KnuthConjecture.Network.FreePairCut

set_option autoImplicit false

/-! # The sharp face of a branching primary comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open RowPair
namespace BranchRow

variable (h : BranchRow σ n a q i j r p)
include h

theorem expose (hi : n.d i = 2) (hj : n.d j = 1) :
    ∃ m, ExposedRow σ.Dom (target σ) n m i j q ∧
      ∀ s ∈ m.R, i ∈ s → q ∉ s := by
  have pair : PairRow n i j := ⟨_,h.turn.row,h.row.length_eq,h.ir,h.jr⟩
  obtain ⟨m,w,ex⟩ := pair.expose h.opt.run h.basic h.left h.right h.ne hj (by omega)
  obtain ⟨t,ht,ep⟩ := ex.row
  have np := h.opt.no_pair (nonconstant h.inst (by have := h.big; omega)) h.basic.normal
  have eq : r = t := Classical.byContradiction fun e =>
    h.ne (np _ h.turn.row _ ht e i h.ir (ep.mem_iff.mpr (by simp))
      j h.jr (ep.mem_iff.mpr (by simp)))
  subst t
  have ew : w = q := by
    have := h.row.mem_iff.mp (ep.mem_iff.mpr List.mem_cons_self)
    have no := h.opt.run.lin.out ex.aux
    simp [show w ≠ i by rintro rfl; exact no h.left,show w ≠ j by rintro rfl; exact no h.right] at this
    exact this
  subst w
  refine ⟨_,ex,?_⟩
  intro s hs hi' hq'
  have ne : r ≠ s := by
    rintro rfl
    have jmem := ex.run.lin.rows j (List.mem_flatten.mpr ⟨_,hs,h.jr⟩)
    have : j ∉ m.X := by
      rw [ex.inputs]
      simp [h.opt.run.lin.sep h.right h.turn.aux,h.opt.run.lin.inputs.not_mem_erase]
    have jy := (List.mem_append.mp jmem).resolve_left this
    exact h.opt.run.lin.out (ex.auxiliary jy) h.right
  exact (h.opt.run.lin.sep h.left h.turn.aux) (np _ h.turn.row _ (ex.rows hs) ne i h.ir hi' q h.qr hq')

theorem private_six (he : ∀ b, cost11 σ (xor11 (a i) (a j)) p b = 6)
    (hi : n.d i = 2) (hj : n.d j = 1) : False := by
  obtain ⟨m,ex,no⟩ := h.expose hi hj
  obtain ⟨b,hb⟩ := h.free_phase he
  let τ := side σ a i j p b
  have hp := h.big
  have fee : phi11 σ - phi11 (side σ a i j p b) = 6 := he b
  have hd := h.rank b
  have ht := h.fit.sub (h.sub b)
  have run := (ex.run.restrict (h.sub b).dom).target (sub_target h.fit.inst (h.sub b))
  have qi := (h.opt.run.lin.sep h.left h.turn.aux).symm
  have ix : i ∈ m.X := by rw [ex.inputs];exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h.ne).mpr h.left)
  have qx : q ∈ m.X := by rw [ex.inputs];exact List.mem_cons_self
  have fixed : Fixed τ.Dom (m.port q) := by rw [Net.port,ex.values];exact h.fixed b
  have free : FreeAt τ.Dom (target τ) m.v (m.X.erase i) i := by
    intro x hx
    obtain ⟨y,hy,eq,nei,agree⟩ := hb x hx
    rw [ex.values]
    refine ⟨y,hy,eq,?_,nei⟩
    intro w hw
    obtain ⟨wi,wx⟩ := run.lin.inputs.mem_erase_iff.mp hw
    rw [ex.inputs] at wx
    rcases List.mem_cons.mp wx with rfl | wx
    · exact (h.fixed b).eq hx hy
    obtain ⟨wj,wx⟩ := h.opt.run.lin.inputs.mem_erase_iff.mp wx
    exact agree _ wx wi wj
  obtain ⟨k,kr,kx,kv,price⟩ := run.free_cut ex.basic (varies_large ht.inst (by omega)) ix
    (by have := ex.partner;omega) qx qi fixed free no (by rw [ex.gates];exact h.apart he)
    (by rw [ex.gates];exact h.opt.different (nonconstant h.inst (by omega)))
  have fit : Fit τ k := by
    refine ⟨ht.inst,kr,?_⟩
    intro w hw
    obtain ⟨wq,wx⟩ := (run.lin.inputs.erase i).mem_erase_iff.mp (kx hw)
    have mem := List.mem_of_mem_erase wx
    rw [ex.inputs] at mem
    have orig := ht.atoms _ (List.mem_of_mem_erase ((List.mem_cons.mp mem).resolve_left wq))
    exact Same.atom (Same.of_eq (fun x hx => (kv w hw x hx).trans (by rw [ex.values];rfl))) orig
  have := h.lowerIH.large fit (by unfold τ;omega) (by unfold τ;omega)
  have := ex.price
  have := ex.degree
  have := h.branch
  have := h.price
  unfold τ at *
  omega

theorem swap : BranchRow σ n a q j i r p :=
  ⟨⟨h.toMainCase,h.turn,h.right,h.left,h.row.trans ((List.Perm.swap _ _ _).cons _),
    h.pivot,h.different.symm⟩,h.branch⟩

theorem light : ∃ b, cost11 σ (xor11 (a i) (a j)) p b = 4 := by
  apply h.alternatives.resolve_right
  intro he
  have := (h.six he).2.1
  rcases h.repeat_one with hi | hj
  · exact h.private_six he hi (by omega)
  apply h.swap.private_six _ hj (by omega)
  have eq : xor11 (a j) (a i) = xor11 (a i) (a j) := by
    funext x
    exact Bool.xor_comm _ _
  rw [eq]
  exact he

theorem three : n.d q = 3 := by
  obtain ⟨b,hb⟩ := h.light
  exact (h.four (Int.le_of_eq hb)).1

#print axioms light
#print axioms three

end BranchRow
end KnuthNet
