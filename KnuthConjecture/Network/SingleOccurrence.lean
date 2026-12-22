import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.BranchDegree

set_option autoImplicit false

/-! # The support of a degree-four column occurring once -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

theorem weight_sum (n : Net) (I : Rows) (q : Nat)
    (bound : ∀ r ∈ I, rowWeight n r ≤ 3 + r.count q) :
    I.flatten.length + (privateInputs n.X n.R n.P I.flatten).length ≤
      3 * I.length + I.flatten.count q := by
  induction I with
  | nil => simp [privateInputs]
  | cons r I ih =>
    have h := ih (fun _ e => bound _ (List.mem_cons_of_mem _ e))
    have hr := bound r List.mem_cons_self
    simp only [rowWeight,privateInputs,List.flatten_cons,List.filter_append,List.length_append,
      List.count_append,List.length_cons] at h hr ⊢
    omega

structure SingleOccurrence (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (I J : Rows) : Prop
    extends MainCase σ n a where
  pack : Packed n
  rows : SupportRows n q I J
  four : n.d q = 4
  one : I.flatten.count q = 1

namespace SingleOccurrence
variable (h : SingleOccurrence σ n a q I J)
include h

theorem many : I.length < (places n.X I).length := by
  apply Nat.lt_of_not_ge
  intro small
  have hs := h.rows
  have lin := ((Simplifies.refl h.fit.run.lin h.fit.run.holds).perm hs.perm).lin
  obtain ⟨U,Z,hm,hu⟩ := hs.iso.minor lin.square hs.aux
  have hw := weight_sum n I q (fun _ e => (h.at_four h.pack hs h.four e).1)
  have hc : (places n.X I).length + 2 * I.length + 2 * (boundary Z I).length ≤
      I.flatten.length + 1 := inverse_count lin hs.iso hm hu
  have hv : 3 * I.length ≤ I.flatten.length := by
    have lem (K : Rows) (hk : ∀ r ∈ K, 3 ≤ r.length) : 3 * K.length ≤ K.flatten.length := by
      induction K with
      | nil => simp
      | cons r K ih =>
        have := ih (fun _ he => hk _ (List.mem_cons_of_mem _ he))
        have := hk _ List.mem_cons_self
        rw [List.length_cons,List.flatten_cons,List.length_append]
        omega
    exact lem I (fun _ e => h.basic.normal.wide _ (hs.row e))
  have := h.one
  have := h.four
  have ha := h.positive h.pack hs (by omega) hm hu (by rw [hs.allowance_eq];omega)
  rw [hs.allowance_eq] at ha
  omega

end SingleOccurrence

namespace MainCase

variable (h : MainCase σ n a) (pack : Packed n) (hs : SupportRows n q I J)
    (hd : 3 ≤ n.d q) (one : I.flatten.count q = 1)
    (thin : ∀ s ∈ I, rowWeight n s ≤ 3 + s.count q)
include h pack hs hd one thin

theorem quartet (hr : r ∈ I) (ir : i ∈ r) (ix : i ∈ n.X) (jr : j ∈ r) (jx : j ∈ n.X)
    (ne : i ≠ j) : ∃ u ∈ n.X, r.Perm [q,i,j,u] := by
  have le := thin _ hr
  have ct : r.count q ≤ 1 := by
    have := (h.basic.normal.distinct _ (hs.row hr)).count (a := q)
    split at this <;> omega
  have hw := h.basic.normal.wide _ (hs.row hr)
  unfold rowWeight at le
  have len : r.length = 4 := by
    apply Classical.byContradiction
    intro ng
    obtain ⟨k,hk,hp⟩ := h.fit.run.row_pivot (hs.row hr)
    have ku := h.fit.run.lin.sep ix hp.aux
    have kv := h.fit.run.lin.sep jx hp.aux
    have perm : [k,i,j].Perm r := perm_of_nodup_subset145 _ _ (by simp [ku.symm,kv.symm,ne])
      (by simp [hk,ir,jr]) (by simp;omega)
    exact h.no_pair_sum hp.aux (hs.degree h.basic hd hp.aux
      (List.mem_flatten.mpr ⟨_,hr,hk⟩)) ix jx ne (h.fit.run.row_xor (hs.row hr) perm.symm)
  have qr := List.count_pos_iff.mp (by omega : 0 < r.count q)
  have iq := h.fit.run.lin.sep ix hs.aux
  have jq := h.fit.run.lin.sep jx hs.aux
  have sub : [q,i,j] ⊆ r := by simp [qr,ir,jr]
  obtain ⟨L,perm⟩ := split_subset (h.basic.normal.distinct _ (hs.row hr))
    (show [q,i,j].Nodup from by simp [iq.symm,jq.symm,ne]) sub
  have := perm.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at this
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (by omega : L.length = 1)
  change r.Perm [q,i,j,u] at perm
  refine ⟨_,?_,perm⟩
  have ur : u ∈ r := perm.mem_iff.mpr (by simp)
  have qr : q ∈ r := perm.mem_iff.mpr (by simp)
  have hu := h.fit.run.lin.rows u (List.mem_flatten.mpr ⟨_,hs.row hr,ur⟩)
  apply (List.mem_append.mp hu).resolve_right
  intro uy
  have hI := List.perm_cons_erase hr
  have iso : Isolates n.Y (I.erase r) u := by
    intro z hz
    have e := hs.iso z hz
    rw [par_perm hI.flatten,List.flatten_cons,par_append,par_perm perm] at e
    change xor (xor (z q) (xor (z i) (xor (z j) (xor (z u) false)))) _ = z q at e
    rw [hz i (h.fit.run.lin.avoid ix),hz j (h.fit.run.lin.avoid jx)] at e
    simp only [Bool.xor_false,Bool.false_xor] at e
    exact xor_residual e
  have sup : SupportRows n u (I.erase r) (r::J) :=
    ⟨uy,hs.perm.trans ((hI.append_right J).trans List.perm_middle.symm),iso⟩
  have hd := hs.degree h.basic hd uy (List.mem_flatten.mpr ⟨_,hr,ur⟩)
  obtain ⟨s,he,hw⟩ := h.selected pack sup hd
  have hv := thin s (List.mem_of_mem_erase he)
  have eq := one
  rw [hI.flatten.count_eq,List.flatten_cons,List.count_append] at eq
  have := List.count_pos_iff.mpr qr
  have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨s,he,List.count_pos_iff.mp
    (by omega : 0 < s.count q)⟩)
  omega

end MainCase
end KnuthNet
