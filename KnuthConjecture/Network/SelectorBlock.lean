import KnuthConjecture.Network.SelectorCut
import KnuthConjecture.Network.BlockNext

set_option autoImplicit false

/-! # Forcing a successor of the control bit

If its reader adds the control bit to a different primary, that
sum can be set to either constant by one extra XOR at q. Blocking an
AND at the sum would save more than that.
-/

namespace KnuthNet.Selector

open KnuthMatrix KnuthChart

variable {σ ρ : State145} {n : Net} {a : Nat → Nat} {q k j : Nat} {g b : Box}
  (h : Selector σ ρ n a q k)
include h

theorem block (hj : j ∈ n.X) (nj : j ≠ k) (nq : j ≠ q)
    (hg : g ∈ n.G) (gk : g.reads k) (gj : g.reads j)
    (hb : b ∈ n.G) (bc : b.conj = true) (br : b.reads g.dst) : False := by
  obtain ⟨d,hd⟩ := Box.blocked_value (h.run.sound _ hb) bc br
  have lin := Bool.eq_false_iff.mpr (fun e => h.linear ⟨_,hg,e,gk⟩)
  have op : Same σ.Dom (n.port g.dst) (fun x => xor (n.v x k) (n.v x j)) := by
    have hh := h.run.sound _ hg
    unfold Box.ok at hh
    rw [lin] at hh
    rcases Box.ports gk gj nj.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hh
    exact (show Op σ.Dom false _ _ _ from hh).swap
  obtain ⟨u,hu⟩ := op.phase
  obtain ⟨w,hw⟩ := h.fixed
  let c x := xor d (n.v x g.dst)
  obtain ⟨e,sub,ans,val⟩ := h.choose c
  have hj' (x) (hx : ρ.Dom x) : n.v (e x) j = n.v x j := by simp [val x hx j hj,nj,nq]
  have force (x) (hx : ρ.Dom x) : n.v (e x) g.dst = d := by
    have he : n.v (e x) g.dst = xor u (xor (n.v (e x) k) (n.v (e x) j)) := hu _ (sub x hx)
    have ha : n.v x g.dst = xor u (xor (n.v x k) (n.v x j)) := hu _ (h.sub x hx)
    rw [he,hj' _ hx,val x hx k h.aux,ite_eq_left (.inr rfl)]
    unfold c
    rw [ha]
    cases d <;> cases u <;> cases n.v x k <;> cases n.v x j <;> rfl
  have hp := h.big
  let t := {n with v := n.v ∘ e}
  have run : Runs ρ.Dom (target ρ) t := h.run.sample e sub ans
  obtain ⟨m,hm,hx,hv,hl⟩ := run.block_next h.basic.live (nonconstant h.clean (by omega))
    h.aux hj nj.symm h.once hg gk gj hb br ⟨d,force⟩ (by
      obtain ⟨b,hb⟩ := hd
      exact ⟨b,fun x hx => hb _ ⟨sub _ hx,force _ hx⟩⟩)
  change m.X = n.X.erase k at hx
  change m.price + 4 ≤ n.price at hl
  change m.v = n.v ∘ e at hv
  have qx : q ∈ m.X := by rw [hx]; exact (List.mem_erase_of_ne h.ne).mpr h.mem
  have jx : [j] ⊆ m.X.erase q := by
    intro i hi
    obtain rfl := List.mem_singleton.mp hi
    apply (List.mem_erase_of_ne nq).mpr
    rw [hx]
    exact (List.mem_erase_of_ne nj).mpr hj
  have same : Same ρ.Dom (m.port q) (fun x => xor (n.port q x) (parityOver [j] (m.v x))) := by
    apply Same.of_phase (b := xor d (xor u w))
    intro x hx'
    rw [Net.port,hv]
    change n.v (e x) q = xor _ (xor (n.v x q) (xor (n.v (e x) j) false))
    rw [val x hx' q h.mem,ite_eq_left (.inl rfl),hj' x hx',Bool.xor_false]
    unfold c
    have he : n.v x g.dst = xor u (xor (n.v x k) (n.v x j)) := hu _ (h.sub x hx')
    rw [he,show n.v x k = w from hw x hx']
    simp [Bool.xor_comm,Bool.xor_left_comm]
  obtain ⟨m',v,hm',hmx,hinput,hkeep,_,price⟩ :=
    hm.replace_input qx jx (by simp) (n.port q) same
  have fit : Fit ρ m' := by
    refine ⟨inst11_of_inst37 h.clean,hm',?_⟩
    intro i hi
    change Atom ρ (m'.port i)
    rw [hmx] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [hinput]
      obtain ⟨hz,he⟩ := h.reads _ h.mem h.ne
      exact atom_iff.mpr (.inr ⟨_,h.clean.normal.realSub _ hz,he⟩)
    obtain ⟨ni,hi⟩ := (run.lin.inputs.erase k |>.mem_erase_iff).mp (hx ▸ hi)
    have him : i ∈ m.X := hx.symm ▸ hi
    obtain ⟨nk,hi⟩ := h.run.lin.inputs.mem_erase_iff.mp hi
    rw [hkeep _ him,Net.port,hv]
    obtain ⟨hz,he⟩ := h.reads _ hi nk
    refine atom_iff.mpr (.inr ⟨_,h.clean.normal.realSub _ hz,Same.trans ?_ he⟩)
    exact Same.of_eq (fun x hx => show n.v (e x) i = n.v x i by simp [val _ hx _ hi,ni,nk])
  have := h.below.lower.large fit (by omega) h.rank
  have := h.cost
  simp at price
  omega

#print axioms block

end KnuthNet.Selector
