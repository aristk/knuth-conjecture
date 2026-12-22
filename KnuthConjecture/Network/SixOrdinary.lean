import KnuthConjecture.Network.SixFive
import KnuthConjecture.Network.DataGate
import KnuthConjecture.Network.SixThree
import KnuthConjecture.Network.SoloPartner
import KnuthConjecture.Network.CubeMasks
import KnuthConjecture.Network.AntiBalance

set_option autoImplicit false

/-! # Ordinary optimal circuits of rank five with six signs -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat} {A V : List Nat}
    {v : Values} {b c : Bool}
variable {i j : Nat} {g : Box}

open TableSearch

structure Ordinary (σ : State145) (n : Net) (a : Nat → Nat) : Prop where
  inst : Inst37 σ
  dim : σ.Fp.length = 5
  card : σ.Re.length = 6
  opt : Opt σ.Dom (target σ) (Input σ) n
  basic : Basic n
  reads : Reads σ n a
  empty : n.Y = []

namespace Ordinary

variable (h : Ordinary σ n a)
include h

theorem phi : phi11 σ = 18 := by rw [phi11,h.inst.noAux,h.dim,h.card];rfl
theorem rows : n.R = [] :=
  List.eq_nil_of_length_eq_zero (by simpa [h.empty] using h.opt.run.lin.square.size)
theorem gates : n.G.length = n.gates := by simp [Net.gates,h.rows]
theorem count (hi : i ∈ n.X) : (refs n.G n.o).count i = n.d i := by
  simpa [h.rows] using (n.degree (List.mem_append_left _ hi)).symm

theorem run : Run σ n a n.v n.G n.o := by
  have act : Active σ.Dom (target σ) n.X n.G n.v n.o :=
    ⟨by simpa [Net.U,h.empty] using h.opt.run.chain,h.opt.run.sound,h.opt.run.result,h.basic.live,
     h.opt.run.ordinary_used h.basic h.empty,h.opt.run.lin.inputs,
     h.opt.different (nonconstant h.inst (by rw [h.phi];decide))⟩
  exact ⟨act,read h.inst h.reads (fun _ _ => rfl),h.gates⟩

theorem index : σ.Re.length + 3 ≤ 2 * σ.Fp.length := by rw [h.dim,h.card];decide

theorem rigid_price (no : ∀ i ∈ n.X, ¬AndInput n i)
    (rigid : ¬Symmetry σ n a) : 8 ≤ n.G.length := by
  obtain ⟨m,hm⟩ := h.opt.run.masks h.empty a
  have items := (List.filter_append_perm Box.conj n.G).length_eq
  rw [List.length_append] at items
  have a1 := hm.and_bound h.inst rigid h.opt.run
  have a2 := hm.xor_bound h.inst rigid no (G := n.G) (fun _ he => he)
    (fun _ hg _ i hr => h.run.chain.cover _ (hr.ref hg n.o))
  rw [h.dim] at a1 a2
  omega

theorem forced (no : ∀ i ∈ n.X, ¬AndInput n i) : 7 ≤ n.G.length := by
  apply Nat.le_of_not_gt
  intro small
  have hp : Partner n.X n.G n.o := by
    intro g hg hand
    exact ⟨fun hi => (no _ hi ⟨_,hg,hand,.inl rfl⟩).elim,
      fun hi => (no _ hi ⟨_,hg,hand,.inr rfl⟩).elim⟩
  have len := h.opt.run.occurrences h.basic h.empty h.rows
  have extra := h.opt.run.beta h.basic
  have t := h.reads.touch_rank h.opt.run h.inst (by rw [h.phi];decide) h.index h.empty hp
    (by rw [len,h.dim];have := h.gates;omega)
  let A := n.G.filter Box.conj
  have cp : CoversAnd n.G (A.map Box.a ++ A.map Box.b) := by
    intro g hg hand
    have m : g ∈ A := List.mem_filter.mpr ⟨hg,hand⟩
    exact ⟨List.mem_append_left _ (List.mem_map_of_mem m),
      List.mem_append_right _ (List.mem_map_of_mem m)⟩
  obtain ⟨_,_,hc,_⟩ := h.reads.and_masks h.opt.run h.empty cp
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (by rw [h.dim];decide : 0 < σ.Fp.length)
  have lower := hc.rank_succ h.inst h.index (real_of_mem h.inst (h.inst.normal.pivotsSub i hi))
  rw [h.dim,List.length_cons,List.length_map,List.length_append,List.length_map,List.length_map] at lower
  have eq : A = interior n.X n.G := by
    unfold A interior
    rw [List.filter_filter]
    apply List.filter_congr
    intro g hg
    by_cases hand : g.conj = true
    · have off : touches n.X g ≠ true := by
        intro onGate
        rcases touches_iff.mp onGate with h|h
        · exact no _ h ⟨_,hg,hand,.inl rfl⟩
        exact no _ h ⟨_,hg,hand,.inr rfl⟩
      simp [hand,off]
    simp [hand]
  rw [eq] at lower
  have := interior_le n.X n.G
  rw [h.dim] at t
  omega

theorem price_without_and (no : ∀ i ∈ n.X, ¬AndInput n i) (orient : Oriented σ b c) :
    4 + Block.fee c ≤ n.G.length := by
  cases c
  · exact h.forced no
  apply h.rigid_price no
  intro sym
  have hb : Balanced σ := by
    rcases sym.classify h.opt.run h.reads h.inst h.index with anti|⟨hb,_⟩
    · exact anti.balanced h.inst (by rw [h.phi]; decide)
    exact hb
  have zero : bias σ % 3 = 0 := hb.1
  cases b <;> simp [Oriented] at orient <;> omega

end Ordinary

end KnuthNet.Six
