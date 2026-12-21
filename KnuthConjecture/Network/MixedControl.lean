import KnuthConjecture.Network.PairedControl

set_option autoImplicit false

/-! # An XOR fed by exactly one shifted primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem fixed_aux (corr : TwoCorrections n q r x y) (hy : c ∈ k.Y)
    (he : e ∈ n.U) (ef : merged f i j e = some c) : e = c := by
  obtain ⟨ey,eq⟩ := h.pre_aux hy he (h.to_aux hy ef)
  apply eq.resolve_right
  rintro ⟨L,hl,el⟩
  have ec : c ∈ n.Y := by
    apply (List.mem_append.mp (h.aux_old hy)).resolve_left
    have hm := h.glue.subset hy
    rw [h.rename.aux] at hm
    exact fun hx => h.trace.run.lin.out hm (h.old ▸ hx)
  obtain ⟨_,_,S,T,K,es,et,perm,hq,_⟩ := corr.rows h.toBranchRow
  have no {z l : Nat} (hz : z ∈ n.X) (eq : L.Perm [q,l,z]) : False := by
    have := (eq.symm.trans el).mem_iff.mp (by simp : z ∈ [q,l,z])
    simp [h.fit.run.lin.sep hz h.turn.aux,h.fit.run.lin.sep hz ey,h.fit.run.lin.sep hz ec] at this
  rcases List.mem_cons.mp (perm.mem_iff.mp hl) with eq | hm
  · exact no (Classical.choose_spec corr.left).input (eq ▸ es)
  rcases List.mem_cons.mp hm with eq | hm
  · exact no (Classical.choose_spec corr.right).input (eq ▸ et)
  exact hq (List.mem_flatten.mpr ⟨_,hm,el.mem_iff.mpr (by simp)⟩)

theorem mixed_control (pack : Packed n) (hs : PairedShape τ k a u x y z' c e A B) :
    c ∈ k.Y ∧ (∃ L ∈ k.R, L.Perm [x,c,y]) ∧
    Same σ.Dom (n.port c) (fun v => xor (n.v v q) (xor (n.v v x) (n.v v y))) := by
  obtain ⟨_,_,hx,hy,ne,_⟩ := hs.pair
  have corr := h.corrected pack hs.pair
  have no := fun C => h.no_pair_mixer (C := C) pack hs
  obtain ⟨hc,L,hl,el⟩ := h.row_mixer pack hx hy ne hs.mixer no
  have he : e = z' := hs.route.resolve_right (by
    rintro ⟨⟨C,hc,ed,ac,cx,cy⟩,_⟩;exact no C hc ed ac cx cy)
  obtain ⟨T,ht,im⟩ := h.origin hs.gate
  obtain ⟨l,tl,lc⟩ := Box.reads.preimage im hs.tx
  have uy := h.fit.run.chain.cover _ (tl.refs ht _)
  have ul := (h.control_input pack corr.left hc uy lc).resolve_right (by
    rintro ⟨_,hm,ac,rq,_⟩;exact h.no_and pack ⟨_,hm,ac,rq⟩)
  have eql := h.fixed_aux corr hc (List.mem_append_right _ ul.1) lc
  subst l
  obtain ⟨tz,_⟩ := h.last_input pack corr hs.gate hs.conj hs.right (he ▸ hs.ty) hs.qj hs.ij ht im
  have value : Same τ.Dom (k.port c) (fun v => xor (k.v v x) (k.v v y)) :=
    h.eq.fit.run.row_xor hl (el.trans (List.Perm.swap _ _ _))
  have old := (h.common (List.mem_append_right _ ul.1) lc).2
  rw [Net.port,h.total] at value
  obtain ⟨s,phase'⟩ := h.mixer_phase hx hy ul.1 (old.trans value)
  have phase := phase'.trans ((Same.refl _ _).xor
    ((h.signed_input (h.before hx).1).xor (h.signed_input (h.before hy).1)))
  obtain ⟨a₁,b₁,va⟩ := h.pair_encoding pack hs.pair
  obtain ⟨a₂,b₂,vb⟩ := h.combined (x := x) (y := y) (z' := z') (u := u)
    (F := comparisonXor s) (G := lastBit) ht im hs.conj tl tz (he ▸ hs.xy) phase
    (h.signed_input (h.before hs.right).1)
  have code₁ : encodes σ n a i j b u (a y) (a z') (a x) A (comparisonAnd a₁ b₁) := va
  have eq := TestsBoth.mixed a₁ b₁ s a₂ b₂ (h.shape_codes pack hs code₁ vb)
  subst s
  simp only [Bool.and_true] at phase
  exact ⟨hc,⟨_,hl,el⟩,phase.trans (h.difference_eq.symm.xor
    ((h.signed_input (h.before hx).1).xor (h.signed_input (h.before hy).1)).symm)⟩

end PairTrace
end KnuthNet
