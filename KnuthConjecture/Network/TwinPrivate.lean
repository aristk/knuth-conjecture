import KnuthConjecture.Network.TwoCounts

set_option autoImplicit false

/-! # A private input on the face lifts through a private correction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

structure PrivateShift (n : Net) (q i e : Nat) (s : Row) : Prop where
  end' : PrivateEnd n e s
  input : i ∈ n.X
  row : s.Perm [q,e,i]
  once : n.d i = 1

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h

theorem private_shift (pack : Packed n) (hi : i ∈ k.X) (hd : k.d i = 1)
    (hc : Correction n q r i e) (ef : f e = some i) (er : e ∈ refs n.G n.o)
    (hx : σ.Dom x) (hy : σ.Dom y) (hi' : n.v x i ≠ n.v y i) (hq : n.v x q = n.v y q)
    (same : ∀ l ∈ n.X, l ≠ i → n.v x l = n.v y l) :
    ∃ s, PrivateShift n q i e s := by
  obtain ⟨ey,eq⟩ := hc.aux h.row h.opt.run.lin
  have ne := h.opt.run.lin.sep hc.input ey
  have nq := h.opt.run.lin.sep hc.input h.aux
  have ui : i ∈ n.U := List.mem_append_left _ hc.input
  have ue : e ∈ n.U := List.mem_append_right _ ey
  have cnt := h.counts pack hi hc ef
  obtain ⟨s,hs,pL⟩ := hc.row
  have si := pL.mem_iff.mpr (by simp : i ∈ [q,e,i])
  have se := pL.mem_iff.mpr (by simp : e ∈ [q,e,i])
  obtain ⟨ns,sm⟩ := h.fit.run.lin.square.rows.mem_erase_iff.mp hs
  have pi := List.count_pos_iff.mpr si
  have pe := List.count_pos_iff.mpr se
  have po := List.count_pos_iff.mpr (mem_ports.mpr ⟨er,ue⟩ : e ∈ n.P)
  change 0 < n.P.count e at po
  let R := (n.R.erase r).erase s
  have perm : n.R.Perm (r :: s :: R) := (List.perm_cons_erase h.row.row).trans
    ((List.perm_cons_erase hs).cons _)
  have both (l) : n.d l = r.count l + (s.count l + R.flatten.count l) + n.P.count l := by
    rw [Net.d,Net.L,List.count_append,perm.flatten.count_eq,List.flatten_cons,List.flatten_cons,
      List.count_append,List.count_append]
  have bi := both i
  have be := both e
  have ni : i ∉ R.flatten := List.count_eq_zero.mp (by omega)
  have en : e ∉ R.flatten := List.count_eq_zero.mp (by omega)
  have ho : ∀ l ∈ n.U, l ≠ i → l ≠ e → n.v x l = n.v y l := by
    have H := h.row.run h.fit.run
    let z l := if l = i ∨ l = e then n.v x l else n.v y l
    have he : ∀ l ∈ (n.turn q r).U, n.v x l = z l := by
      apply H.lin.unique
      · intro l hl
        unfold z
        split
        · rfl
        rename_i no
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hq
        exact same _ hl (not_or.mp no).1
      intro L hl
      by_cases els : L = s
      · subst L
        apply par_congr
        intro l hu
        rcases List.mem_cons.mp (pL.mem_iff.mp hu) with rfl | hu
        · simp [z,hq,Ne.symm nq,Ne.symm eq]
        exact (ite_eq_left (show l = i ∨ l = e by simpa [or_comm] using hu)).symm
      have hh := (List.mem_erase_of_ne els).mpr hl
      refine ((h.fit.run.holds _ (List.mem_of_mem_erase hl)).eq hx hy).trans (par_congr ?_)
      intro l hu
      exact (ite_eq_right (show ¬(l = i ∨ l = e) by
        rintro (rfl | rfl) <;> first | exact ni (List.mem_flatten.mpr ⟨_,hh,hu⟩) |
          exact en (List.mem_flatten.mpr ⟨_,hh,hu⟩))).symm
    exact fun _ hl li le => (he _ (h.row.names.mem_iff.mp hl)).trans
      (ite_eq_right (not_or.mpr ⟨li,le⟩))
  have neq : n.v x e ≠ n.v y e := by
    intro he
    have eq := (hc.signal h.fit.run).symm.agree hx hy he
    rw [hq] at eq
    exact hi' (by simpa using eq)
  have even : parityOver r [i,e].contains = false := by
    rw [par_congr (y := xorDir (n.v x) (n.v y)) (by
      intro l hl
      by_cases li : l = i
      · simp [li,xorDir,hi']
      by_cases le : l = e
      · simp [le,xorDir,neq]
      have hu := h.opt.run.lin.rows _ (List.mem_flatten.mpr ⟨_,h.row.row,hl⟩)
      simp [li,le,xorDir,ho _ hu li le])]
    change parityOver r (fun j => xor (n.v x j) (n.v y j)) = false
    rw [parityOver_xor]
    rw [show parityOver r (n.v x) = parityOver r (n.v y) from (h.fit.run.holds _ h.row.row).eq hx hy,Bool.xor_self]
  have small : r.count i + r.count e ≤ 1 := by
    have nd := h.basic.normal.distinct _ h.row.row
    by_cases ir : i ∈ r
    · have nn : e ∉ r := fun et => ne (h.no_pair s sm r h.row.row ns i si ir e se et)
      simp [nd.count,ir,nn]
    simp [nd.count,ir]
    split <;> decide
  rw [parityOver_filter145,← count_over_subset (show [i,e].Nodup by simp [ne])] at even
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,decide_eq_false_iff_not] at even
  refine ⟨s,⟨ey,sm,se,?_,by omega⟩,hc.input,pL,by omega⟩
  rw [perm.flatten.count_eq,List.flatten_cons,List.flatten_cons,List.count_append,List.count_append]
  omega

end TwinPivot
#print axioms TwinPivot.private_shift
end KnuthNet
