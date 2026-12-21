import KnuthConjecture.Network.SwitchSum

set_option autoImplicit false

/-! # Accounting for the readers of two corrected ports -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h

local notation "τ₀" => cut11 σ t p false


theorem coupling_bound (pack : Packed n) (hi : i ∈ k.X) (hc : Correction n q r i e)
    (ef : f e = some i) :
    1 ≤ (n.R.erase r).flatten.count e ∧
    (n.R.erase r).flatten.count e + (refs n.G n.o).count e ≤ k.d i + 1 := by
  obtain ⟨L,hl,el⟩ := hc.row
  have pos := List.count_pos_iff.mpr (List.mem_flatten.mpr
    ⟨_,hl,el.mem_iff.mpr (by simp : i ∈ [q,e,i])⟩)
  have he := (hc.aux h.row h.fit.run.lin).1
  refine ⟨List.count_pos_iff.mpr (List.mem_flatten.mpr
    ⟨_,hl,el.mem_iff.mpr (by simp : e ∈ [q,e,i])⟩),?_⟩
  have cnt := h.counts pack hi hc ef
  rw [n.degree (List.mem_append_left _ hc.input),n.degree (List.mem_append_right _ he),
    (List.perm_cons_erase h.row.row).flatten.count_eq,List.flatten_cons,List.count_append,
    (List.perm_cons_erase h.row.row).flatten.count_eq,List.flatten_cons,List.count_append] at cnt
  omega

theorem single_coupled (pack : Packed n) (hs : ShiftedPair n q r i j e d g)
    (hj : j ∈ k.X) (df : f d = some j) (one : k.d j = 1) : Coupled n r e d := by
  obtain ⟨pos',le⟩ := h.coupling_bound pack hj hs.right df
  have pos := List.count_pos_iff.mpr (hs.second.refs hs.gate n.o)
  have sole := sole_of_count hs.gate hs.second (by omega : (refs n.G n.o).count d = 1)
  exact ⟨by omega,sole.out,fun t ht td => (sole.only _ ht td).symm ▸ And.intro hs.conj hs.first⟩

theorem double_coupled (pack : Packed n) (hs : ShiftedPair n q r i j e d g)
    (ht : ShiftedPair n q r i j e d A) (diff : g ≠ A)
    (hj : j ∈ k.X) (df : f d = some j) (two : k.d j = 2) :
    Coupled n r e d ∧ 2 ≤ (refs n.G n.o).count d := by
  obtain ⟨pos',le⟩ := h.coupling_bound pack hj hs.right df
  have pos := List.count_pos_iff.mpr (hs.second.refs hs.gate n.o)
  have high : 2 ≤ (refs n.G n.o).count d := by
    apply Nat.le_of_not_gt
    intro low
    exact diff ((sole_of_count hs.gate hs.second
      (by omega : (refs n.G n.o).count d = 1)).only _ ht.gate ht.second).symm
  let m := {n with R := []}
  have hu : d ∈ m.U := List.mem_append_right _ (hs.right.aux h.row h.fit.run.lin).1
  have low : m.d d ≤ 2 := by rw [m.degree hu];change 0 + (refs n.G n.o).count d ≤ 2;omega
  obtain ⟨_,out,read⟩ := Net.two_uses (n := m) hs.gate hs.second ht.gate ht.second diff hu low
  refine ⟨⟨by omega,out,?_⟩,high⟩
  intro t hh td
  rcases read t hh td with rfl | rfl
  · exact ⟨hs.conj,hs.first⟩
  exact ⟨ht.conj,ht.first⟩

theorem switch (pack : Packed n) (hs : ShiftedPair n q r i j e d g) (hc : Coupled n r e d)
    (he : d ∈ r → e ∈ r) : ∃ R, PairSwitch σ n a q r i j e d g R := by
  obtain ⟨R,hr⟩ := h.clear_column hs hc he
  exact ⟨_,h.toMainCase,h.row,hs,hc,hr,h.balanced pack,h.swings pack hs.left⟩

theorem lone (pack : Packed n) (hp : PairedAt k A i j) (di : k.d i = 2) (dj : k.d j = 2)
    (hp' : PairedAt k B i j) : A = B := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨⟨e,d,g,hs,ei,dj',im⟩,_⟩ := h.twice_pair pack hp di dj
  obtain ⟨⟨e',d',T,ht,_,_,im'⟩,_⟩ := h.twice_pair pack hp' di dj
  obtain rfl := h.unique hs.left ht.left
  obtain rfl := h.unique hs.right ht.right
  have diff : g ≠ T := fun e => ne (Option.some.inj (im.symm.trans (e ▸ im')))
  by_cases he : d ∈ r → e ∈ r
  · obtain ⟨hc,high⟩ := h.double_coupled pack hs ht diff hp.2.2.2.1 dj' dj
    obtain ⟨_,sw⟩ := h.switch pack hs hc he
    have := sw.single
    omega
  obtain ⟨hc,high⟩ := h.double_coupled pack hs.swap ht.swap diff hp.2.2.1 ei di
  obtain ⟨_,sw⟩ := h.switch pack hs.swap hc (fun e => (he fun _ => e).elim)
  have := sw.single
  omega

end TwinPivot
#print axioms TwinPivot.lone
end KnuthNet
