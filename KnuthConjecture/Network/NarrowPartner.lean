import KnuthConjecture.Network.NarrowSupport

set_option autoImplicit false

/-! # Paying for a second column on the same support -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}

namespace NarrowSupport
variable (h : NarrowSupport σ n a q I J r)
include h

theorem shared (he : e ∈ n.Y) (ne : e ≠ q) (hi : e ∈ I.flatten) :
    ∃ r₁ ∈ I, ∃ r₂ ∈ I, r₂ ≠ r₁ ∧ e ∈ r₁ ∧ e ∈ r₂ ∧ q ∉ r₂ := by
  have two := h.rows.iso.two he hi ne.symm
  have := (h.basic.normal.distinct _ (h.rows.row h.row)).count (a := e)
  have tail : 0 < (I.erase r).flatten.count e := by
    rw [(List.perm_cons_erase h.row).flatten.count_eq,List.flatten_cons,List.count_append] at two
    split at this <;> omega
  obtain ⟨s,hs,es⟩ := List.mem_flatten.mp (List.count_pos_iff.mp tail)
  have si := List.mem_of_mem_erase hs
  have := count_once (h.basic.normal.distinct _ (h.rows.row si)) es
  rw [(List.perm_cons_erase si).flatten.count_eq,List.flatten_cons,List.count_append] at two
  obtain ⟨v,hv,ve⟩ := List.mem_flatten.mp (List.count_pos_iff.mp
    (by omega : 0 < (I.erase s).flatten.count e))
  have nd := (List.nodup_append.mp (h.rows.perm.nodup_iff.mp h.fit.run.lin.square.rows)).1
  exact ⟨v,List.mem_of_mem_erase hv,s,si,(nd.mem_erase_iff.mp hv).1.symm,ve,es,(h.thin _ hs).2⟩

theorem partner (side : BlockSide σ τ n a q t p b g) (first : ¬Balanced σ → FirstAnd n g)
    (ge : g.reads e) (ne : e ≠ q) (hi : e ∈ I.flatten) (hd : n.d e ≤ 3) :
    Resolved σ n a q g := by
  rcases List.mem_append.mp (h.fit.run.lin.rows e (h.rows.sub hi)) with hx | hy
  · obtain ⟨s,hs,es⟩ := List.mem_flatten.mp hi
    exact side.limited first h.rows hs (by rw [h.equal _ hs];decide) ge ne (.inr ⟨hx,.inr es⟩)
  obtain ⟨r₁,h₁,r₂,h₂,diff,er,es,off⟩ := h.shared hy ne hi
  obtain ⟨_,_,after⟩ := h.after_gate side.gate side.conj
  have pv := h.rows.pivot h.fit.run h₁
  have st := after.staged pv
  have mem := (List.mem_erase_of_ne diff).mpr (h.rows.row h₂)
  have eq := n.degree (List.mem_append_right _ hy)
  rw [(List.perm_cons_erase pv.row).flatten.count_eq,List.flatten_cons,List.count_append,
    (List.perm_cons_erase mem).flatten.count_eq,List.flatten_cons,List.count_append] at eq
  have := List.count_pos_iff.mpr er
  have := List.count_pos_iff.mpr es
  have := List.count_pos_iff.mpr (ge.refs side.gate n.o)
  have zero := List.count_eq_zero.mp
    (show ((n.R.erase r₁).erase r₂).flatten.count e = 0 by omega)
  have no := after.omit_gate ge (by omega)
  have fee := after.staged_price pv side.arg
  rw [h.equal _ h₁] at fee
  obtain ⟨st',earn⟩ := st.drop_row ((List.mem_erase_of_ne ne).mpr hy) mem off zero
    (fun e => no (mem_ports.mp e).1) (d' := 4 + _) (by unfold Earns;rw [← Nat.add_assoc];exact Nat.le_of_eq fee)
  have := h.basic.normal.wide _ (h.rows.row h₂)
  exact side.resolve first after st' (earn.mono (by omega)) (earn.mono (by omega))

end NarrowSupport
end KnuthNet
