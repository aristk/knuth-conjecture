import KnuthConjecture.Network.TrioRow

set_option autoImplicit false

/-! # Exclusion of a blocking argument given by three primary readings -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace Trio
variable (h : Trio σ n a q i j u r)
include h

theorem branch (pack : Packed n) (hd : 3 ≤ n.d q) (hg : g ∈ n.G) (hc : g.conj = true)
    (gq : g.reads q) (first : ¬Balanced σ → FirstAnd n g) : False := by
  obtain ⟨H,L,after⟩ := h.after_gate hg hc
  have st := after.staged h.turn
  have pay : Earns n (n.staged q g r H) q (4 + L.length) := by
    have := after.staged_price h.turn gq
    have := h.savings
    unfold Earns;omega
  obtain ⟨τ,t,p,b,side⟩ := after.block_side pack h.turn.aux gq
    (h.no_branch_sum h.turn.aux hd ⟨_,hg,hc,gq⟩) st (pay.mono (by omega))
  have plane : TrioPlane σ τ n a q i j u r t b := ⟨h,side.value,side.face⟩
  have off (w) (hw : w ∈ r) (wx : w ∈ n.X) : ¬g.reads w := by
    intro gw
    have res := side.limited first h.rows List.mem_cons_self (by rw [h.savings];omega)
      gw (h.fit.run.lin.sep wx h.turn.aux) (.inr ⟨wx,.inr hw⟩)
    exact h.odd res.even.2
  obtain ⟨_,res⟩ := plane.residue side after st pay (h.staged_x after)
    (List.Subset.refl _) (fun nil w hw hx => h.staged_d after nil hw hx (off w hw hx))
  exact plane.impossible res

theorem private_end (pack : Packed n) (hd : n.d q = 2) (no : ¬Colliding σ n q)
    (hg : g ∈ n.G) (hc : g.conj = true) (gq : g.reads q)
    (ge : g.reads e) (ne : e ≠ q) (pe : PrivateEnd n e r₂)
    (aux : ∀ w ∈ r₂, w ∉ n.X) : False := by
  obtain ⟨H,L,after⟩ := h.after_gate hg hc
  obtain ⟨st,fee⟩ := after.staged_end h.rows List.mem_cons_self gq ge ne pe
  have pay := fee.mono (l := 4 + L.length) (by
    have := h.fit.run.wide _ pe.row
    rw [h.savings];omega)
  obtain ⟨τ,t,p,b,side⟩ := after.block_side pack h.turn.aux gq no st (pay.mono (by omega))
  have plane : TrioPlane σ τ n a q i j u r t b := ⟨h,side.value,side.face⟩
  have off (w) (wx : w ∈ n.X) : ¬g.reads w := fun gw =>
    (h.fit.run.lin.sep wx pe.aux) ((gq.pair ge ne.symm gw).resolve_left (h.fit.run.lin.sep wx h.turn.aux))
  suffices ∃ m, TrioResidue σ τ n a q r t b m by
    obtain ⟨_,res⟩ := this
    exact plane.impossible res
  apply plane.residue side after st pay (h.staged_x after) (fun _ e => List.mem_of_mem_erase e)
  intro nil w hw wx
  have hx := (mem_omit.mp (show w ∈ omitNames [q,g.dst] (n.staged q g r H).X by
    rw [h.staged_x after];exact wx)).1
  have eq := h.staged_d after nil hw wx (off w wx)
  have old : r₂ ∈ (n.staged q g r H).R :=
    (List.mem_erase_of_ne (h.rows.apart h.fit.run.lin List.mem_cons_self pe ne).symm).mpr pe.row
  have hh : (n.unpaired q g r H e r₂).X = (n.staged q g r H).X := rfl
  rw [Net.degree _ (List.mem_append_left _ (hh.symm ▸ hx))]
  rw [Net.degree _ (List.mem_append_left _ hx),(List.perm_cons_erase old).flatten.count_eq,
    List.flatten_cons,List.count_append,List.count_eq_zero.mpr (show w ∉ r₂ from fun e => aux w e wx),
    Nat.zero_add] at eq
  exact eq

#print axioms branch
#print axioms private_end

end Trio
end KnuthNet
