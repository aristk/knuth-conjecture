import KnuthConjecture.Network.NoSelector

set_option autoImplicit false

/-! # The two comparison rows account for all corrections -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

structure TwoCorrections (n : Net) (q : Nat) (r : Row) (x y : Nat) : Prop where
  left : Corrected n q r x
  right : Corrected n q r y
  ne : x ≠ y

namespace TwoCorrections
variable (h : TwoCorrections n q r x y)
include h

theorem swap : TwoCorrections n q r y x := ⟨h.right,h.left,h.ne.symm⟩

theorem rows (hr : BranchRow σ n a q i j r p) :
    ∃ e α S T K, S.Perm [q,e,x] ∧ T.Perm [q,α,y] ∧
      (n.R.erase r).Perm (S::T::K) ∧ q ∉ K.flatten ∧ q ∉ refs n.G n.o := by
  obtain ⟨e,he⟩ := h.left
  obtain ⟨α,ha⟩ := h.right
  obtain ⟨S,hs,se⟩ := he.row
  obtain ⟨T,ht,te⟩ := ha.row
  have ne : T ≠ S := by
    intro eq
    subst T
    have := (se.symm.trans te).mem_iff.mp (by simp : x ∈ [q,e,x])
    simp [hr.fit.run.lin.sep he.input hr.turn.aux,
      hr.fit.run.lin.sep he.input (ha.aux hr.turn hr.fit.run.lin).1,h.ne] at this
  have perm := (List.perm_cons_erase hs).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr ht)).cons _)
  have := hr.twice
  rw [(n.turn q r).degree (List.mem_append_left _ List.mem_cons_self)] at this
  change (n.R.erase r).flatten.count q + (refs n.G n.o).count q = 2 at this
  rw [perm.flatten.count_eq] at this
  simp only [List.flatten_cons,List.count_append,se.count_eq,te.count_eq,List.count_cons_self] at this
  refine ⟨_,_,_,_,_,se,te,perm,List.count_eq_zero.mp ?_,List.count_eq_zero.mp ?_⟩ <;> omega

theorem only (hr : BranchRow σ n a q i j r p) (hz : Corrected n q r z') : z' = x ∨ z' = y := by
  obtain ⟨e,α,S,T,K,se,te,perm,hq,_⟩ := h.rows hr
  obtain ⟨w,hw⟩ := hz
  obtain ⟨L,hl,le⟩ := hw.row
  have aux {a c : Nat} {R : Row} (hs : R ∈ n.R.erase r) (ha : a ∈ n.X)
      (hp : R.Perm [q,c,a]) (eq : L = R) : z' = a := by
    have hc : Correction n q r a c := ⟨ha,_,hs,hp⟩
    have := (le.symm.trans (eq.symm ▸ hp)).mem_iff.mp (by simp : z' ∈ [q,w,z'])
    simpa [hr.fit.run.lin.sep hw.input hr.turn.aux,
      hr.fit.run.lin.sep hw.input (hc.aux hr.turn hr.fit.run.lin).1] using this
  rcases List.mem_cons.mp (perm.mem_iff.mp hl) with eq | hh
  · exact .inl (aux (perm.mem_iff.mpr (by simp)) (Classical.choose_spec h.left).input se eq)
  rcases List.mem_cons.mp hh with eq | hh
  · exact .inr (aux (perm.mem_iff.mpr (by simp)) (Classical.choose_spec h.right).input te eq)
  exact (hq (List.mem_flatten.mpr ⟨_,hh,le.mem_iff.mpr (by simp)⟩)).elim

end TwoCorrections


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem correction_bit (pack : Packed n) (ha : A ∈ k.G) (ac : A.conj = true)
    (hx : x ∈ k.X) (hc : C ∈ n.G) (im : C.image (merged f i j) = some A)
    (ce : C.reads e) (ec : merged f i j e = some x) :
    ∃ s : Bool, (s = true ↔ Corrected n q r x) ∧
      Same σ.Dom (n.port e) (fun v => xor (difference a i j b v && s) (signBit σ v (a x))) := by
  rcases (h.primary_route pack hc im ha ac ce hx ec).2 with ⟨rfl,_⟩ | he
  · refine ⟨false,⟨by simp,?_⟩,by simpa using h.signed_input (h.before hx).1⟩
    rintro ⟨l,hl⟩
    obtain ⟨L,hm,eq⟩ := hl.row
    exact ((h.old_position hc ((Box.of_image im).2.2.2.trans ac) ce (h.before hx).1).2.2
      (.inl ⟨L,hm,by rw [eq.length_eq];rfl,eq.mem_iff.mpr (by simp),eq.mem_iff.mpr (by simp)⟩)).elim
  refine ⟨true,⟨fun _ => ⟨_,he⟩,fun _ => rfl⟩,?_⟩
  simp only [Bool.and_true]
  exact (he.signal h.fit.run).trans (h.difference_eq.xor (h.signed_input he.input))

theorem pair_bits (pack : Packed n) (ha : A ∈ k.G) (ac : A.conj = true)
    (hx : x ∈ k.X) (hy : y ∈ k.X) (ne : x ≠ y) (ax : A.reads x) (ay : A.reads y) :
    ∃ s t l r' : Bool, (s = true ↔ Corrected n q r x) ∧ (t = true ↔ Corrected n q r y) ∧
      Same σ.Dom (n.port A.dst) (fun v =>
        xor l (xor (difference a i j b v && s) (signBit σ v (a x))) &&
        xor r' (xor (difference a i j b v && t) (signBit σ v (a y)))) := by
  obtain ⟨C,hc,im⟩ := h.origin ha
  obtain ⟨e,ce,ex⟩ := Box.reads.preimage im ax
  obtain ⟨α,ca,ea⟩ := Box.reads.preimage im ay
  obtain ⟨s,hs,se⟩ := h.correction_bit pack ha ac hx hc im ce ex
  obtain ⟨t,ht,st⟩ := h.correction_bit pack ha ac hy hc im ca ea
  obtain ⟨l,r,he⟩ := h.and_code hc im ac ce ca ex ea ne se st
  exact ⟨_,_,_,_,hs,ht,he⟩

end PairTrace
end KnuthNet
