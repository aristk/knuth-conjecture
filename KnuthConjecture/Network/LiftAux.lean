import KnuthConjecture.Network.LostLift

set_option autoImplicit false

/-! # Both incoming wires of the lifted AND are affine auxiliaries -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

namespace LiftCore
variable (h : LiftCore σ τ n a m d f u i j x y g e c ρ W H L)
include h

theorem not_gate (pack : Packed n) (ha : A ∈ L) (he : A.dst = e) : False := by
  have hi := (h.lost ha).resolve_right (fun hj =>
    h.ne (Option.some.inj (h.ei.symm.trans (he ▸ h.swap.send ha hj))))
  obtain ⟨q,hq,ne,eq,hu,hc⟩ := h.top pack ha hi
  have hm := (h.old (List.mem_append_left _ ha)).1
  have st : Steady σ n x q := by
    apply Classical.byContradiction
    intro hn
    have := h.one.start q (mem_ports.mpr ⟨hq.refs hm _,hu⟩) hn
    rw [eq] at this
    contradiction
  obtain ⟨s,t,b,hs⟩ := Box.and_phases (h.fit.run.sound _ hm) hc hi hq ne
  rw [he] at hs
  have fix := h.toLiftPair.swap.fixed h.equal.flip
  have force (z) (hz : ρ.Dom z) : n.v z e = xor b (xor s (n.v z i)) := by
    obtain ⟨hv,ei,ej⟩ := (h.equal.dom _).mp hz
    have hh := h.varies hv ei ej
    rw [hs _ hv,hs _ (dom_translate hv h.first.shift),← st _ hv] at hh
    rw [hs _ hv]
    cases eq : xor t (n.v z q) <;> simp [eq] at hh ⊢
  apply h.active h.group h.equal
  refine ⟨n.v ρ.x0 i,fun z hz => ?_⟩
  have hh : n.v z e = n.v ρ.x0 e := fix.eq hz (base ρ)
  rw [force _ hz,force _ (base ρ)] at hh
  exact Bool.xor_right_inj.mp (Bool.xor_right_inj.mp hh)

theorem auxiliary (pack : Packed n) : e ∈ n.Y := by
  rcases List.mem_append.mp h.operand with hp | hg
  · rcases List.mem_append.mp (mem_ports.mp hp).2 with hx | hy
    · have ne : e ≠ i := fun eq => h.direct (eq ▸ h.ge)
      obtain ⟨hz,hi,hj⟩ := (h.equal.dom _).mp (base ρ)
      exact (h.varies hz hi hj (h.stays hz hx ne)).elim
    exact hy
  obtain ⟨A,ha,eq⟩ := mem_ids.mp hg
  rcases List.mem_cons.mp (h.perm.mem_iff.mp ha) with rfl | ha'
  · have hh := h.routed_gate
    rw [eq,h.ei] at hh
    exact (h.fresh (List.mem_append_left _ (eq.symm ▸ (Option.some.inj hh) ▸ h.input))).elim
  rcases List.mem_append.mp ha' with hl | hr
  · exact (h.not_gate pack hl eq).elim
  exact (h.absent (h.live _ hr) (eq.symm ▸ h.ei)).elim

theorem empty (pack : Packed n) : L = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro A ha
  obtain ⟨hm,ne⟩ := h.old (List.mem_append_left _ ha)
  have no : A.dst ∉ n.U := fun e => h.fit.run.chain.sep e (mem_ids.mpr ⟨_,hm,rfl⟩)
  have nr : ¬g.reads A.dst := by
    intro hg
    apply no
    apply List.mem_append_right
    rcases h.ge.pair h.gc h.sep hg with eq | eq
    · exact eq.symm ▸ h.auxiliary pack
    exact eq.symm ▸ h.swap.auxiliary pack
  have hg := (refs_perm h.perm _).mem_iff.mp (h.basic.live _ hm)
  simp only [refs,arguments_refs,List.mem_append,List.mem_cons] at hg
  rcases hg with hg | hg
  · exact nr (.inl hg)
  rcases hg with hg | hg
  · exact nr (.inr hg)
  rcases hg with hg | hg
  · obtain ⟨B,hb,hr⟩ := mem_arguments.mp hg
    rcases h.lost hb with hi | hj
    · exact h.passes ha (h.other hb hi hr (fun e => no (List.mem_append_left _ (e ▸ h.input)))).1
    exact h.passes ha (h.swap.other hb hj hr (fun e => no (List.mem_append_left _ (e ▸ h.swap.input)))).1
  rcases h.lost ha with hi | hj
  · exact h.absent hg (h.send ha hi)
  exact h.swap.absent hg (h.swap.send ha hj)

theorem once (pack : Packed n) : n.R.flatten.count i = 1 ∧ i ∉ refs n.G n.o := by
  have hd := h.degree
  rw [h.empty pack] at hd
  have hi := h.budget.1
  simp [arguments] at hd
  have he := n.degree (List.mem_append_left _ h.input)
  exact ⟨by omega,List.count_eq_zero.mp (by omega)⟩

end LiftCore
end KnuthNet
