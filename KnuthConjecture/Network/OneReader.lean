import KnuthConjecture.Network.SelectorInput

set_option autoImplicit false

/-! # No conjunction reads a branching sum -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

structure ControlLink (σ : State145) (n : Net) (a : Nat → Nat) (q e x y : Nat) : Prop
    extends MainCase σ n a where
  aux : e ∈ n.Y
  other : q ∈ n.Y
  diff : e ≠ q
  shared : ∃ L ∈ n.R, e ∈ L ∧ q ∈ L
  reader : AndInput n e
  left : x ∈ n.X
  right : y ∈ n.X
  ne : x ≠ y
  val : Same σ.Dom (n.port e) (fun v => xor (n.v v x) (n.v v y))


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem selector_link (pack : Packed n) (hs : VisibleSelector τ k a u x y z' c A B)
    (hy : c ∈ k.Y) : ¬AndInput n q ∧ ∃ e t, ControlLink σ n a q e x t := by
  obtain ⟨C,hc,im⟩ := h.origin hs.gate
  obtain ⟨e,ce,ec⟩ := Box.reads.preimage im hs.control
  obtain ⟨E,he,im'⟩ := h.origin hs.other
  obtain ⟨l,el,lc⟩ := Box.reads.preimage im' hs.test
  obtain ⟨ey,t,ht,xt,val⟩ := h.selector_input pack hs hy hc im ce ec
  have cc := (Box.of_image im).2.2.2.trans hs.first
  have ac := (Box.of_image im').2.2.2.trans hs.second
  have xx := (h.before hs.input).1
  have no {A B : Box} := h.no_double_at (A := A) (B := B) ey xx ht xt val
  have cr := h.repeated_corrected pack hs.input ⟨_,hs.gate,hs.first,hs.arg⟩
    (by rw [hs.twice];decide)
  have ue : e ∈ n.U := List.mem_append_right _ ey
  have ef := h.to_aux hy ec
  have ec' (ha : AndInput n q) := h.no_link cr ha hy ue ef
  rcases h.control_input pack cr hy (h.fit.run.chain.cover _ (el.refs he _)) lc with
     ⟨ly,eq⟩ | ⟨T,tm,ta,tq,tc,te⟩
  · have ne : e ≠ l := fun e => no (A := C) (B := E)
      ⟨hc,cc,ce,he,ac,e ▸ el,fun t => hs.diff (Option.some.inj (im.symm.trans (t ▸ im')))⟩
    have link : ∃ L ∈ n.R.erase r, e ∈ L ∧ q ∈ L := by
      by_cases en : e = c
      · obtain ⟨L,hl,eq⟩ := (h.pre_aux hy (List.mem_append_right _ ly) (h.to_aux hy lc)).2.resolve_left
          (fun e => ne (en.trans e.symm))
        exact ⟨_,hl,eq.mem_iff.mpr (by simp [en]),eq.mem_iff.mpr (by simp)⟩
      obtain ⟨L,hl,eq⟩ := (h.pre_aux hy ue ef).2.resolve_left en
      exact ⟨_,hl,eq.mem_iff.mpr (by simp),eq.mem_iff.mpr (by simp)⟩
    obtain ⟨L,hl,le,lq⟩ := link
    have nq : e ≠ q := by intro e;rw [e,h.mark] at ef;contradiction
    exact ⟨fun ha => ne ((ec' ha).trans (eq ha).symm),_,_,
      ⟨h.toMainCase,ey,h.turn.aux,nq,⟨_,List.mem_of_mem_erase hl,le,lq⟩,
        ⟨_,hc,cc,ce⟩,xx,ht,xt,val⟩⟩
  have ne : C ≠ T := by
    intro eq
    have mark := h.mark
    have bad : C.reads q := eq.symm ▸ tq
    obtain ⟨ca,cb,_⟩ := Box.of_image im
    rcases bad with ea | eb
    · rw [← ea] at ca;simp [merged,mark] at ca
    rw [← eb] at cb;simp [merged,mark] at cb
  exact (no (A := C) (B := T) ⟨hc,cc,ce,tm,ta,(ec' ⟨_,tm,ta,tq⟩) ▸ tc,ne⟩).elim

theorem no_and (pack : Packed n) : ¬AndInput n q := by
  intro ha
  have sep := h.separate pack (h.single_correction ha)
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := h.smaller.visible_selector sep h.obstruction
  have hy := (h.row_mixer pack hs.input hs.left hs.qi hs.mixer (hs.not_aux sep)).1
  exact (h.selector_link pack hs hy).1 ha

end PairTrace

theorem BranchRow.no_and_packed (h : BranchRow σ n a q i j r p) (pack : Packed n) : ¬AndInput n q := by
  obtain ⟨τ,b,hc | hc⟩ := h.exact
  · obtain ⟨_,_,_,_,ht⟩ := h.restrict hc
    exact ht.no_and pack
  obtain ⟨_,_,_,_,ht⟩ := h.swap.restrict hc
  exact ht.no_and pack

theorem FunctionalPair.no_and (h : FunctionalPair σ n a q i j) : ¬AndInput n q := by
  obtain ⟨_,_,hr,pack,he⟩ := h.realize
  rintro ⟨g,hg,hc,gq⟩
  exact hr.no_and_packed pack ⟨_,(he g hc).mpr hg,hc,gq⟩

#print axioms FunctionalPair.no_and
end KnuthNet
