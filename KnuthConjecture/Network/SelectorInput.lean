import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.SelectorSignals

set_option autoImplicit false

/-! # A selector gives an original sum of two primary signals -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

theorem VisibleSelector.diff (hs : VisibleSelector σ n a u x y z' c A B) : A ≠ B := by
  intro e
  subst B
  exact hs.qj (Box.reads.eq hs.control hs.arg hs.partner hs.xq hs.xj)

theorem VisibleSelector.not_aux (hs : VisibleSelector σ n a u x y z' c A B) (sep : SeparateAnd n) :
    ∀ C ∈ n.G, C.dst = c → C.conj = true → C.reads x → C.reads y → False :=
  fun _ hc _ ac cx cy => hs.qi (sep _ hc ac _ hs.input cx _ hs.left cy)

theorem MainCase.no_double_at (h : MainCase σ n a) (he : e ∈ n.Y)
    (hx : x ∈ n.X) (hy : y ∈ n.X) (ne : x ≠ y)
    (val : Same σ.Dom (n.port e) (fun v => xor (n.v v x) (n.v v y)))
    (two : TwoReaders n e A B) : False := by
  have high : 3 ≤ n.d e := by
    apply Classical.byContradiction
    intro low
    exact (two.count (List.mem_append_right _ he) (by omega)).1 (h.fit.run.lin.square.det.mem he)
  exact (show FunctionalPair σ n a e x y from ⟨h,he,high,hx,hy,ne,val⟩).no_double two


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem selector_rest (pack : Packed n) (hs : VisibleSelector τ k a u x y z' c A B)
    (ne : y ≠ i) : a i ∉ [u,a y,a z',a x] := by
  have hi : i ∈ k.X := by rw [h.names];exact (List.mem_erase_of_ne h.ne).mpr h.left
  have nx := h.primary_not_merged pack hs.input ⟨_,hs.gate,hs.first,hs.arg⟩
  have nz := h.primary_not_merged pack hs.right ⟨_,hs.other,hs.second,hs.partner⟩
  have inj {l} (hl : l ∈ k.X) := h.eq.reads.injective h.eq.opt h.smaller.varies hi hl
  intro hit
  simp at hit
  rcases hit with e | e | e | e
  · exact hs.unread (List.mem_map.mpr ⟨_,hi,e⟩)
  · exact ne (inj hs.left e).symm
  · exact nz (inj hs.right e).symm
  exact nx (inj hs.input e).symm

theorem selector_solo (hs : VisibleSelector τ k a u x y z' c A B) (ht : AndInput n q) : y ≠ i := by
  intro e
  subst y
  obtain ⟨v,hv⟩ := h.solo ht
  obtain ⟨W,hw⟩ := hs.group.group
  have nd := hw.nodup_iff.mp h.cmp.clean.normal.Renodup
  simp at nd
  have hh := hs.group.negative.single hv.shift
    (hv.rest _ (hw.mem_iff.mpr (by simp)) (by grind))
    (hv.rest _ (hw.mem_iff.mpr (by simp)) (by grind))
    (hv.rest _ (hw.mem_iff.mpr (by simp)) (by grind))
  rw [hv.flip] at hh
  contradiction

theorem selector_input (pack : Packed n) (hs : VisibleSelector τ k a u x y z' c A B)
    (hy : c ∈ k.Y) (hc : C ∈ n.G) (im : C.image (merged f i j) = some A)
    (ce : C.reads e) (ec : merged f i j e = some c) :
    e ∈ n.Y ∧ ∃ t ∈ n.X, x ≠ t ∧ Same σ.Dom (n.port e) (fun v => xor (n.v v x) (n.v v t)) := by
  by_cases ne : y ≠ i
  · obtain ⟨he,val⟩ := h.control_value pack hs hy (h.selector_rest pack hs ne) hc im ce ec
    exact ⟨he,y,(h.before hs.left).1,hs.qi,val⟩
  obtain rfl := Classical.byContradiction ne
  have cr := h.repeated_corrected pack hs.input ⟨_,hs.gate,hs.first,hs.arg⟩
    (by rw [hs.twice];decide)
  obtain ⟨he,_⟩ := (h.control_input pack cr hy (h.fit.run.chain.cover _ (ce.refs hc _)) ec).resolve_right
    (by rintro ⟨_,ht,ac,tq,_⟩;exact h.selector_solo hs ⟨_,ht,ac,tq⟩ rfl)
  have old := (h.common (List.mem_append_right _ he) ec).2
  have same := hs.linear
  rw [Net.port,h.total] at same
  obtain ⟨d,hd⟩ := h.mixer_phase hs.input hs.left he (old.trans same)
  refine ⟨he,?_⟩
  cases d
  · exact ⟨_,h.left,hs.qi,by simpa using hd⟩
  refine ⟨_,h.right,(h.before hs.input).2,hd.trans ?_⟩
  simp only [Bool.and_true]
  have val := h.difference_eq.symm.trans h.signal
  refine (val.xor (Same.refl _ _)).trans (Same.of_eq (fun v _ => ?_))
  have undo (a b c : Bool) : xor (xor a b) (xor c a) = xor c b := by
    rw [Bool.xor_comm c a,xor_cancel_phase,Bool.xor_comm]
  exact undo _ _ _

end PairTrace
end KnuthNet
