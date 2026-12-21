import KnuthConjecture.Network.PrivateSign

set_option autoImplicit false

/-! # At most one use outside the support and the blocking gate -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem SupportRows.other (h : SupportRows n q I J) (pe : PrivateEnd n e r)
    (ne : e ≠ q) : r ∈ J := by
  apply (List.mem_append.mp (h.perm.mem_iff.mp pe.row)).resolve_left
  intro hr
  have two := h.iso.two pe.aux (List.mem_flatten.mpr ⟨_,hr,pe.mem⟩) ne.symm
  have one := pe.single
  rw [h.perm.flatten.count_eq,List.flatten_append,List.count_append] at one
  omega

namespace MainCase
variable (h : MainCase σ n a) (pack : Packed n)
include h pack

theorem spare (hs : SupportRows n q I J) : J.flatten.count q + n.P.count q ≤ 2 := by
  have := h.four_aux pack hs.aux
  have high : n.d q = 4 → I.flatten.count q = 3 := h.three_rows pack hs
  have := List.count_pos_iff.mpr (hs.iso.mem hs.aux)
  rw [Net.d,Net.L,List.count_append,hs.perm.flatten.count_eq,List.flatten_append,
    List.count_append] at *
  omega

theorem two_ports (hq : q ∈ n.Y) : n.P.count q ≤ 2 := by
  obtain ⟨_,_,hs⟩ := h.fit.run.support hq
  have := h.spare pack hs
  omega

theorem sole_port (hq : q ∈ n.Y) (hp : q ∈ n.P) (pe : PrivateEnd n e r)
    (ne : e ≠ q) (hr : q ∈ r) :
    n.d q = 3 ∧ n.P.count q = 1 ∧
    ∀ {w r₂}, PrivateEnd n w r₂ → w ≠ q → q ∈ r₂ → e = w := by
  obtain ⟨I,J,hs⟩ := h.fit.run.support hq
  have hJ := hs.other pe ne
  have jj := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,hJ,hr⟩)
  have := h.spare pack hs
  have := List.count_pos_iff.mpr hp
  have hd : n.d q = 3 := by
    have := h.four_aux pack hq
    have high : n.d q = 4 → I.flatten.count q = 3 := h.three_rows pack hs
    have := List.count_pos_iff.mpr (hs.iso.mem hq)
    rw [Net.d,Net.L,List.count_append,hs.perm.flatten.count_eq,List.flatten_append,
      List.count_append] at *
    omega
  refine ⟨hd,by omega,?_⟩
  intro w r₂ pw nw hw
  apply Classical.byContradiction
  intro neq
  have diff : r₂ ≠ r := fun ex => pe.separate h.fit.run pw.aux pw.single neq (ex ▸ pw.mem)
  have := List.count_pos_iff.mpr (List.mem_flatten.mpr
    ⟨_,(List.mem_erase_of_ne diff).mpr (hs.other pw nw),hw⟩)
  have := List.count_pos_iff.mpr hr
  rw [(List.perm_cons_erase hJ).flatten.count_eq,List.flatten_cons,List.count_append] at *
  omega

end MainCase
end KnuthNet
