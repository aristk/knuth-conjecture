import KnuthConjecture.Network.RareEnd

set_option autoImplicit false

/-! # A primary cannot be paired with a private linear output at the first AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n : Net} {r : Row} {q : Nat} {g : Box} {e : Nat}

namespace PrivateGate
variable (h : PrivateGate σ n a q g e r)
include h

theorem primary_stage (hx : q ∈ n.X) :
    ∃ k, Stage σ n q g (n.G.erase g) k ∧ Earns n k q (n.d q + 1 + (r.length - 2)) := by
  let k := n.openAt g
  have after := h.front h.gate
  have stage : Stage σ n q g (n.G.erase g) k := by
    refine ⟨h.fit.run.openAt h.gate.gate,rfl,?_,?_,rfl,rfl,fun _ e => e,?_⟩
    · simp [k,Net.openAt,hx]
    · intro w hw
      obtain ⟨hw,off⟩ := mem_omit.mp hw
      exact (List.mem_cons.mp hw).resolve_left (fun e => off (by simp [e]))
    intro s hs
    have eq : omitNames [q,g.dst] s = omitNames [q] s := by
      apply List.filter_congr
      intro w hw
      have ne : w ≠ g.dst := fun e => h.fit.run.chain.sep (h.fit.run.lin.rows _
        (List.mem_flatten.mpr ⟨_,hs,hw⟩)) (mem_ids.mpr ⟨_,h.gate.gate,e.symm⟩)
      simp [ne]
    rw [eq]
    exact (single_width h.basic _ _ hs).1
  have earn : Earns n k q (n.d q + 1) := by
    have eq := after.paid (List.mem_append_left _ hx) h.left
    unfold Earns
    rw [Net.open_price h.gate.gate,n.degree (List.mem_append_left _ hx),
      k.degree (List.mem_append_left _ (stage.inputs List.mem_cons_self))]
    simp only [k,Net.openAt];omega
  have no := after.omit_gate h.right (show PrivateWire n e from .inl ⟨_,h.exit⟩).once
  exact ⟨_,stage.drop_row h.exit.aux h.exit.row
    (h.private_partner h.exit h.gate.gate h.gate.conj h.left h.right h.ne)
    h.exit.outside (fun e => no (mem_ports.mp e).1) earn⟩

theorem primary_price (hx : q ∈ n.X) : n.d q = 1 ∧ r.length = 3 := by
  obtain ⟨k,st,earn⟩ := h.primary_stage hx
  obtain ⟨p,pr⟩ := h.reads.primary h.inst h.opt h.basic hx
  obtain ⟨b,hb⟩ := pr.blocking_side h.gate.gate h.gate.conj h.left
  let τ := cut11 σ (input11 (a q)) p b
  have := h.big
  have cut : IsolatedCut σ τ (a q) (xor (σ.sign (a q)) b) :=
    (isolated_of_free h.free pr.real).primary h.inst pr.real (by omega) pr.pivot pr.odd b
  have hs : Sub σ τ := X11.netCutSub h.fit.inst (coordinateEvaluation_boolLinear _) pr.pivot pr.odd b
  have := cut.rank
  have := cut.price
  have after := h.front h.gate
  have run := (st.run.restrict hs.dom).target (sub_target h.fit.inst hs)
  have live : Live k.G k.o := by rw [st.program,st.output];exact after.live
  have ne : q ≠ g.dst := fun e => h.fit.run.chain.sep (List.mem_append_left _ hx)
    (mem_ids.mpr ⟨_,h.gate.gate,e.symm⟩)
  obtain ⟨m,f,tr⟩ := run.trace_inputs live (nonconstant cut.clean (by omega)) st.inputs
    (by simp [ne]) (by
      intro w hw
      rw [Net.port,st.value]
      rcases List.mem_cons.mp hw with rfl|hw
      · exact pr.fixed b
      rw [List.mem_singleton.mp hw];exact hb) st.wide
  obtain ⟨lo,hi⟩ := h.stage_price hs (by omega) (by omega) st earn tr
  have := List.count_pos_iff.mpr after.used
  have := h.basic.normal.wide _ h.exit.row
  have := h.degrees hx
  omega

theorem not_primary (pack : Packed n) (max : MaxInputs σ n) (hx : q ∈ n.X) : False := by
  obtain ⟨once,len⟩ := h.primary_price hx
  have nb : ¬Balanced σ := fun hb => h.first_primary pack hb h.gate h.left hx
  have small : SmallSaving n e := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨I,J,hs,s,hr,hw⟩ := large_saving hn
    have no : ¬Colliding σ n e := fun sum =>
      nb (h.collision_balance hs hr hw ⟨_,h.gate.gate,h.gate.conj,h.right⟩ sum)
    obtain ⟨_,_,_,_,side⟩ := h.full_block pack (hs.pivot h.fit.run hr) hw h.gate.gate
      h.gate.conj h.right no
    exact nb (side.limited (fun _ => h.gate) hs hr hw h.left h.ne
      (.inr ⟨hx,.inl once⟩)).even.1
  obtain ⟨i,j,pr,⟨hi,hj⟩|⟨hi,hj⟩⟩ := h.exit.two h.toMainCase pack small len
  · obtain ⟨_,pair⟩ := h.close_pair pack max h.gate h.right h.left h.ne.symm h.exit
      (s₁ := []) (.inl ⟨rfl,hx,once⟩) hi hj pr
    exact pair.impossible
  obtain ⟨I,J,hs⟩ := h.fit.run.support h.exit.aux
  have cycle := h.exit.cycle h.toMainCase pack small hi hj pr hs
  obtain ⟨_,_,_,_,side⟩ := cycle.face h.gate.gate h.gate.conj h.right
  apply cycle.unused_port (side.absorb h.left h.ne (.inl (h.gate.mem h.left)))
  · intro hy
    exact (h.fit.run.lin.out hy hx).elim
  intro hi
  have := cycle.twice _ (places.mem.mpr ⟨hi,hx⟩)
  omega

end PrivateGate

end KnuthNet
