import KnuthConjecture.Network.PrivateFour

set_option autoImplicit false

/-! # One nonlinear reader leaves at most one shifted primary argument -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

def OneCorrection (n : Net) (q : Nat) (r : Row) : Prop :=
  ∀ x y, Corrected n q r x → Corrected n q r y → x = y

def SeparateAnd (n : Net) : Prop :=
  ∀ g ∈ n.G, g.conj = true → ∀ i ∈ n.X, g.reads i → ∀ j ∈ n.X, g.reads j → i = j

theorem BranchRow.third_row (hr : BranchRow σ n a q i j r p)
    (hs : s ∈ n.R.erase r) (es : s.Perm [q,e,x]) (ht : AndInput n q) :
    ∀ t ∈ n.R.erase r, q ∈ t → t = s := by
  obtain ⟨g,hg,_,gq⟩ := ht
  have pos := List.count_pos_iff.mpr (gq.refs hg n.o)
  have := hr.twice
  rw [(n.turn q r).degree (List.mem_append_left _ List.mem_cons_self)] at this
  change (n.R.erase r).flatten.count q + (refs n.G n.o).count q = 2 at this
  rw [(List.perm_cons_erase hs).flatten.count_eq,List.flatten_cons,List.count_append] at this
  have ps := List.count_pos_iff.mpr (es.mem_iff.mpr (by simp : q ∈ [q,e,x]))
  change s.count q + ((n.R.erase r).erase s).flatten.count q + (refs n.G n.o).count q = 2 at this
  intro t t' tq
  apply Classical.byContradiction
  intro ne
  have := List.count_pos_iff.mpr (List.mem_flatten.mpr
    ⟨_,(List.mem_erase_of_ne ne).mpr t',tq⟩ : q ∈ ((n.R.erase r).erase s).flatten)
  omega

theorem BranchRow.single_correction (h : BranchRow σ n a q i j r p) (ht : AndInput n q) :
    OneCorrection n q r := by
  rintro x y ⟨e,he⟩ ⟨l,hl⟩
  obtain ⟨s,hs,es⟩ := he.row
  obtain ⟨t,tm,et⟩ := hl.row
  obtain rfl := h.third_row hs es ht t tm (et.mem_iff.mpr (by simp))
  have mem := (es.symm.trans et).mem_iff.mp (by simp : x ∈ [q,e,x])
  simpa [h.fit.run.lin.sep he.input h.turn.aux,
    h.fit.run.lin.sep he.input (hl.aux h.turn h.fit.run.lin).1] using mem

theorem Obstructed.same_degree (h : Obstructed σ n a)
    (ha : A ∈ n.G) (ac : A.conj = true)
    (hx : x ∈ n.X) (hy : y ∈ n.X) (ne : x ≠ y) (ax : A.reads x) (ay : A.reads y) :
    (n.d x = 1 ∧ n.d y = 1) ∨ (n.d x = 2 ∧ n.d y = 2) := by
  obtain ⟨_,_,_,one⟩ := h.block hx ha ac ax
  obtain ⟨_,_,_,two⟩ := h.block hy ha ac ay
  rcases one.degree with dx | dx
  · rcases two.degree with dy | dy
    · exact .inl ⟨dx,dy⟩
    obtain ⟨_,_,_,pr⟩ := two.repeat dy
    have := pr.partner hx ne ax
    omega
  obtain ⟨_,_,_,pr⟩ := one.repeat dx
  exact .inr ⟨dx,pr.partner hy ne.symm ay⟩


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem separate (pack : Packed n) (single : OneCorrection n q r) : SeparateAnd k := by
  intro A ha ac x hx ax y hy ay
  apply Classical.byContradiction
  intro ne
  rcases h.smaller.same_degree ha ac hx hy ne ax ay with ⟨dx,dy⟩ | ⟨dx,dy⟩
  · obtain ⟨_,_,_,hp⟩ := h.smaller.block hx ha ac ax
    obtain ⟨u,v,B,hf⟩ := hp.private_four dx hy (Ne.symm ne) ay dy
    have nd := hf.nd
    simp at nd
    have one := h.pair_corrected pack ha ac hx hy ne ax ay
    have two := h.pair_corrected pack hf.other hf.second hf.mem₃ hf.mem₄ nd.2.2 hf.ti hf.tj
    rcases one with a | a <;> rcases two with b | b <;> have := single _ _ a b <;> grind
  exact ne (single _ _ (h.repeated_corrected pack hx ⟨_,ha,ac,ax⟩ (by omega))
    (h.repeated_corrected pack hy ⟨_,ha,ac,ay⟩ (by omega)))

end PairTrace

end KnuthNet
