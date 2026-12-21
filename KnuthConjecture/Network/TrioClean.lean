import KnuthConjecture.Network.TrioPorts

set_option autoImplicit false

/-! # A separating three-unit projection has no zero group at cost four -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem Below.clean_five (ih : Below Lower σ) (h : Fit τ n)
    (hp : 14 < phi11 τ) (hd : τ.Fp.length < σ.Fp.length)
    (he : (n.price : Int) + 5 ≤ phi11 τ) (hs : Separates τ.Dom n)
    (hb : Basic n) : Inst37 τ := by
  apply inst37_of_inst11 h.inst (h.inst.accepts (by omega))
  apply Nat.sub_eq_zero_of_le
  apply nodup_length_le145 _ _ h.inst.pre.Snodup
  intro i hi
  apply Classical.byContradiction
  intro hn
  by_cases read : ∃ q ∈ n.X, Same τ.Dom (n.port q) (coord i)
  · obtain ⟨q,hq,eq⟩ := read
    obtain ⟨ρ,hk,_,pf,rank,fix⟩ :=
      zero_section h.inst (h.inst.accepts (by omega)) (by omega) hi hn
    obtain ⟨m,_,re,_,fee⟩ := (h.sub hk).run.fix_input hb (varies_large hk.inst (by omega))
      hq ((eq.restrict hk.dom).fixed fix)
    have : 0 < n.d q := List.count_pos_iff.mpr (hb.used _ hq)
    have := ih.large ((h.sub hk).rebuilt re) (by omega) (by omega)
    omega
  obtain ⟨_,fit,rank,_,_,_,_,fee⟩ := h.refund_separated hs hi hn
    (fun q hq e => read ⟨_,hq,e⟩)
  have := ih.large fit (by omega) (by omega)
  omega

theorem Identified.mono (h : Identified n m i j) (lin : Lin n.X n.Y n.R n.P)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (ne : i ≠ j) (hm : e ∈ m.X) : n.d e ≤ m.d e := by
  have nj := (lin.inputs.mem_erase_iff.mp (show e ∈ n.X.erase j from h.inputs ▸ hm)).1
  by_cases eq : e = i
  · rw [eq,h.uses hi hj ne];omega
  rw [h.degree hm eq nj];omega

namespace TrioProject
variable (h : TrioProject σ τ n a q i j u r k m)
include h

theorem basic_after : Basic m := by
  refine ⟨h.normal,?_,h.live⟩
  intro e he
  have ne : e ∈ n.X := List.mem_of_mem_erase (h.inputs ▸ he)
  have ke : e ∈ k.X := h.first_X.symm ▸ ne
  have h₁ := h.one.mono (h.turn.run h.fit.run).lin (List.mem_cons_of_mem _ h.third)
    List.mem_cons_self (h.fit.run.lin.sep h.third h.turn.aux) ke
  have h₂ := h.two.mono h.turned.lin (h.first_X.symm ▸ h.left) (h.first_X.symm ▸ h.right)
    h.distinct.1 he
  have := h.turn.count (List.mem_append_left _ ne)
  have := (h.degrees ne).1
  apply List.count_pos_iff.mp
  change 0 < m.d e
  by_cases hr : e ∈ r
  · have := h.heavy _ hr ne
    have := count_once (h.basic.normal.distinct _ h.turn.row) hr
    omega
  have := List.count_eq_zero.mpr hr
  omega

theorem clean (hd : τ.Fp.length < σ.Fp.length) (hc : bill σ τ ≤ 4) :
    Inst37 τ ∧ bill σ τ = 4 := by
  have := h.fee
  have := h.price
  have := h.big
  have := phi_even11 σ
  have := phi_even11 τ
  unfold bill at *
  have := h.lowerIH.large h.after (by omega) hd
  exact ⟨h.lowerIH.clean_five h.after (by omega) hd (by omega) h.separates h.basic_after,
    by omega⟩

end TrioProject
end KnuthNet
