import KnuthConjecture.Network.LiftRows

set_option autoImplicit false

/-! # Two payments force ternary rows with no remaining auxiliary incidences -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {s : Row} {K : Rows}

namespace LiftRows
variable (h : LiftRows σ τ n a m d f u i j x y g e c ρ W H L r s K)
include h

local notation "N" => n.exchanged i j e c g H K

theorem fee : (N).price + r.length + s.length = n.price + 4 := by
  have he := h.fit.run.price
  have hh := h.exchanged_run.price
  have hx := List.length_pos_of_mem h.input
  have hj := (List.mem_erase_of_ne h.ne.symm).mpr h.swap.input
  have hp := List.length_pos_of_mem hj
  rw [h.rows.flatten.length_eq,List.flatten_cons,List.flatten_cons,List.length_append,
    List.length_append,h.rows.length_eq,h.perm.length_eq,h.empty h.pack] at he
  simp only [Net.exchanged,List.length_cons,List.nil_append,List.length_erase_of_mem hj,
    List.length_erase_of_mem h.input] at hh he hp ⊢
  omega

theorem thin : r.length = 3 ∧ e ∉ K.flatten := by
  have eg : g.dst ≠ e := fun eq => h.fresh (List.mem_append_right _ (eq.symm ▸ h.auxiliary h.pack))
  have cg : g.dst ≠ c := fun eq => h.fresh (List.mem_append_right _ (eq.symm ▸ h.swap.auxiliary h.pack))
  have hx : [g.dst,e,c] ⊆ (N).X := by simp [Net.exchanged]
  obtain ⟨b,hb,hc⟩ := h.due h.exchanged_run rfl rfl hx (by simp [eg,cg,h.sep])
    (by
      intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact h.fixed_gate
      · exact h.toLiftPair.swap.fixed h.equal.flip
      exact h.fixed h.equal)
    (fun _ hr => h.new_width h.outside h.sep (h.matched h.pack) (h.subK hr)) (by
      intro q hq hn
      simp only [Net.exchanged,List.mem_cons,List.mem_nil_iff,or_false,not_or] at hq hn
      have hh := ((hq.resolve_left hn.1).resolve_left hn.2.2).resolve_left hn.2.1
      obtain ⟨nj,hm⟩ := (h.fit.run.lin.inputs.erase i).mem_erase_iff.mp hh
      obtain ⟨ni,hm⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp hm
      exact ⟨hm,ni,nj,fun _ _ => rfl⟩)
  have he := (N).degree (List.mem_append_left _ (hx (show e ∈ [g.dst,e,c] by simp)))
  change (N).d e = K.flatten.count e + _ at he
  have hd : 0 < (N).d g.dst := List.count_pos_iff.mpr (List.mem_append_right _
    (mem_ports.mpr ⟨h.seen,List.mem_append_left _ List.mem_cons_self⟩))
  have := h.large_after
  have := h.equal.rank
  have := h.lowerIH.large hb (by omega) (by omega)
  have := h.price
  have := h.equal.price
  have := h.fee
  have := h.fit.run.wide _ h.row
  have := h.fit.run.wide _ h.swap.row
  exact ⟨by omega,List.count_eq_zero.mp (by omega)⟩

theorem quiet (hl : q ∈ K.flatten) (hz : σ.Dom z) :
    n.v z q = n.v (xorDir z x) q := by
  let V := (n.X.erase i).erase j
  have hl' : Lin V ((n.Y.erase e).erase c) K [] := by
    refine ⟨(List.nodup_cons.mp (List.nodup_cons.mp h.lin.names).2).2,?_,by simp,h.lin.square⟩
    intro l hm
    have hh := h.lin.rows _ hm
    exact (List.mem_cons.mp ((List.mem_cons.mp hh).resolve_left
      (fun he => h.swap.thin.2 (he ▸ hm)))).resolve_left (fun he => h.thin.2 (he ▸ hm))
  exact hl'.unique (x := n.v z) (y := n.v (xorDir z x)) (by
    intro t ht
    obtain ⟨ne,hx⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp (List.mem_of_mem_erase ht)
    exact h.stays hz hx ne) (fun _ hr =>
      (h.fit.run.holds _ (h.subK hr)).eq hz (dom_translate hz h.first.shift)) _ (hl'.rows _ hl)

end LiftRows
end KnuthNet
