import KnuthConjecture.Network.EvenMixer

set_option autoImplicit false

/-! # Removing simultaneous occurrences of the two shifted columns -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}


variable {f : Wiring} {g A B : Box} {u w : Nat} {c e d l : Nat} {s : Row}

structure Coupled (n : Net) (r : Row) (e d : Nat) : Prop where
  few : (n.R.erase r).flatten.count d ≤ 1
  out : d ≠ n.o
  gates : ∀ C ∈ n.G, C.reads d → C.conj = true ∧ C.reads e

structure ClearColumn (σ : State145) (n : Net) (q j d : Nat) (R : Rows) : Prop where
  lin : Lin n.X n.Y ([q,d,j]::R) n.P
  hold : Holds σ.Dom n.v R
  wide : ∀ L ∈ R, 3 ≤ L.length
  away : d ∉ R.flatten
  retained : R.flatten ⊆ n.R.flatten
  size : R.flatten.length + 3 = n.R.flatten.length

private theorem substitute_pair (nd : r.Nodup) (di : d ≠ i) (dj : d ≠ j)
    (ne : e ≠ d) (he : d ∈ r → e ∈ r) :
    ∃ L, L.length = r.length ∧ d ∉ L ∧ L ⊆ i::j::r ∧
      ∀ v, xor (v e) (v d) = xor (v i) (v j) → parityOver L v = parityOver r v := by
  by_cases hd : d ∈ r
  · have de := (List.mem_erase_of_ne ne).mpr (he hd)
    let T := (r.erase d).erase e
    have eq : r.Perm (d::e::T) := (List.perm_cons_erase hd).trans
      ((List.perm_cons_erase de).cons _)
    have no : d ∉ T := fun ht => (nd.mem_erase_iff.mp (List.mem_of_mem_erase ht)).1 rfl
    refine ⟨i::j::T,eq.length_eq.symm,by simp [di,dj,no],?_,?_⟩
    · exact List.cons_subset_cons _ (List.cons_subset_cons _
        (fun _ hm => List.mem_of_mem_erase (List.mem_of_mem_erase hm)))
    intro v hv
    rw [par_perm eq]
    change xor (v i) (xor (v j) (parityOver T v)) = xor (v d) (xor (v e) (parityOver T v))
    rw [← Bool.xor_assoc,← Bool.xor_assoc,hv.symm,Bool.xor_comm (v d)]
  exact ⟨r,rfl,hd,fun _ e => by simp [e],fun _ _ => rfl⟩

private theorem parity_corrections (ev : parityOver [q,e,i] x = false)
    (dv : parityOver [q,d,j] x = false) : xor (x e) (x d) = xor (x i) (x j) := by
  simp [parityOver] at ev dv
  have key (a b c d : Bool) (eq : xor a b = xor c d) : xor a c = xor b d := by decide +revert
  exact key _ _ _ _ (ev.symm.trans dv)

namespace TwinPivot
variable (h : TwinPivot σ n a q t p r m k f)
include h

theorem clear_column (hs : ShiftedPair n q r i j e d g) (hc : Coupled n r e d)
    (he : d ∈ r → e ∈ r) : ∃ R, ClearColumn σ n q j d R := by
  obtain ⟨L,hl,el⟩ := hs.left.row
  obtain ⟨S,hs',es⟩ := hs.right.row
  let R := (n.R.erase r).erase S
  have perm : n.R.Perm (r::S::R) := (List.perm_cons_erase h.row.row).trans
    ((List.perm_cons_erase hs').cons _)
  have old (l) (hm : l ∈ R) := List.mem_of_mem_erase (List.mem_of_mem_erase hm)
  have ed := (hs.right.aux h.row h.fit.run.lin).1
  have ee := (hs.left.aux h.row h.fit.run.lin).1
  have di := (h.fit.run.lin.sep hs.left.input ed).symm
  have dj := (h.fit.run.lin.sep hs.right.input ed).symm
  obtain ⟨H,len,nd,sub,par'⟩ := substitute_pair (h.basic.normal.distinct _ h.row.row) di dj hs.ne he
  have ld : L ≠ S := by
    intro eq
    have := (el.symm.trans (eq.symm ▸ es)).mem_iff.mp (by simp : e ∈ [q,e,i])
    simp [(hs.left.aux h.row h.fit.run.lin).2,hs.ne,(h.fit.run.lin.sep hs.right.input ee).symm] at this
  have lr : L ∈ R := (List.mem_erase_of_ne ld).mpr hl
  have mem (i) (hi : i ∈ L) := List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hl,hi⟩
  have ix := mem _ (el.mem_iff.mpr (by simp : i ∈ [q,e,i]))
  have sx : [q,d,j] ⊆ n.R.flatten :=
    fun _ e => List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs',es.mem_iff.mpr e⟩
  have retained : (H::R).flatten ⊆ n.R.flatten := by
    intro a ha
    obtain ⟨b,hb,ab⟩ := List.mem_flatten.mp ha
    rcases List.mem_cons.mp hb with rfl | hb
    · rcases List.mem_cons.mp (sub ab) with rfl | ha
      · exact ix
      rcases List.mem_cons.mp ha with rfl | ha
      · exact sx (by simp)
      exact List.mem_flatten.mpr ⟨_,h.row.row,ha⟩
    exact List.mem_flatten.mpr ⟨_,old _ hb,ab⟩
  have eq (z) (zl : parityOver L z = false) (zs : parityOver [q,d,j] z = false) :=
    par' z (parity_corrections (by rw [← par_perm el];exact zl) zs)
  refine ⟨H::R,⟨⟨h.fit.run.lin.names,?_,h.fit.run.lin.ports,⟨h.fit.run.lin.square.cols,?_,?_⟩⟩,
    ?_,?_,?_,retained,?_⟩⟩
  · intro l hl
    apply h.fit.run.lin.rows
    rw [List.flatten_cons,List.mem_append] at hl
    exact hl.elim (@sx l) (@retained l)
  · rw [← h.fit.run.lin.square.size,perm.length_eq];rfl
  · intro w hw hh
    apply h.fit.run.lin.square.det w hw
    intro b hb
    have zs := hh _ List.mem_cons_self
    have tail (l) (hl : l ∈ R) := hh l (by simp [hl])
    rcases List.mem_cons.mp (perm.mem_iff.mp hb) with rfl | hb
    · rw [← eq w (tail L lr) zs]
      exact hh _ (by simp)
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [par_perm es]
      exact zs
    exact tail _ hb
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨parityOver b (n.v σ.x0),fun x hx => bxor_false145 ?_⟩
      have hh {l} (hl : l ∈ n.R) := h.fit.run.holds.diff hx (base σ) hl
      have hd := hh (List.mem_of_mem_erase hs')
      rw [par_perm es] at hd
      have hv := (eq _ (hh (old _ lr)) hd).trans (hh h.row.row)
      rw [par,← parityOver_xor]
      exact hv
    exact h.fit.run.holds _ (old _ hb)
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [len];exact h.fit.run.wide _ h.row.row
    exact h.fit.run.wide _ (old _ hb)
  · rw [List.flatten_cons,List.mem_append]
    refine not_or.mpr ⟨nd,List.count_eq_zero.mp ?_⟩
    have bound := hc.few
    rw [(List.perm_cons_erase hs').flatten.count_eq,List.flatten_cons,List.count_append] at bound
    have pos := List.count_pos_iff.mpr (es.mem_iff.mpr (by simp : d ∈ [q,d,j]))
    unfold R
    omega
  rw [perm.flatten.length_eq]
  simp [len,es.length_eq]
  omega

end TwinPivot
end KnuthNet
