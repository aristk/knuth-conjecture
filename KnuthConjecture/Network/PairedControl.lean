import KnuthConjecture.Network.PairedCodes

set_option autoImplicit false

/-! # The only surviving control changes by the comparison bit -/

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

theorem shape_outside (pack : Packed n) (hs : PairedShape τ k a u x y z' c e A B) :
    a i ∉ [u,a y,a z',a x] := by
  obtain ⟨ha,ac,hx,hy,_,ax,ay⟩ := hs.pair
  have third : AndInput k z' := by
    rcases hs.route with eq | ⟨_,E,he,ec,_,_,ez⟩
    · exact ⟨_,hs.gate,hs.conj,eq ▸ hs.ty⟩
    exact ⟨_,he,ec,ez⟩
  have nx := h.not_merged_name pack hx ⟨_,ha,ac,ax⟩
  have ny := h.not_merged_name pack hy ⟨_,ha,ac,ay⟩
  have nz := h.not_merged_name pack hs.right third
  have nu : a i ≠ u := by
    intro eq
    have hu : i ∈ k.X := by rw [h.names];exact (List.mem_erase_of_ne h.ne).mpr h.left
    exact hs.unread (List.mem_map.mpr ⟨_,hu,eq⟩)
  simp [nu,nx,ny,nz]

theorem shape_codes {F G : SignalCode} (pack : Packed n) (hs : PairedShape τ k a u x y z' c e A B)
    (ha : encodes σ n a i j b u (a y) (a z') (a x) A F)
    (hb : encodes σ n a i j b u (a y) (a z') (a x) B G) : TestsBoth F G :=
  h.tests hs.group (h.shape_outside pack hs) hs.output ha hb

theorem no_pair_mixer (pack : Packed n) (hs : PairedShape τ k a u x y z' c e A B)
    (hm : C ∈ k.G) (ed : C.dst = c) (ac : C.conj = true)
    (cx : C.reads x) (cy : C.reads y) : False := by
  obtain ⟨ha,_,hx,hy,ne,_⟩ := hs.pair
  have corr := h.corrected pack hs.pair
  have cp : PairedAt k C x y := ⟨hm,ac,hx,hy,ne,cx,cy⟩
  obtain ⟨l,r₁,v1⟩ := h.pair_encoding pack hs.pair
  obtain ⟨s,r₂,v2⟩ := h.pair_encoding pack cp
  have code₁ : encodes σ n a i j b u (a y) (a z') (a x) A (comparisonAnd l r₁) := v1
  have code₂ : evaluates σ n a i j b u (a y) (a z') (a x) C.dst (comparisonAnd s r₂) := v2
  have code₃ : evaluates σ n a i j b u (a y) (a z') (a x) z' lastBit :=
    h.signed_input (h.before hs.right).1
  obtain ⟨T,ht,im⟩ := h.origin hs.gate
  obtain ⟨tc,_⟩ := h.read_middle corr hm ht im (ed ▸ hs.tx)
  have dn : C.dst ≠ e := ed.symm ▸ hs.xy
  rcases hs.route with eq | ⟨_,E,he,ec,ed',ea,ez⟩
  · obtain ⟨tz,_⟩ := h.last_input pack corr hs.gate hs.conj hs.right (eq ▸ hs.ty) hs.qj hs.ij ht im
    obtain ⟨a,b,val⟩ := h.combined ht im hs.conj tc tz (eq ▸ dn) code₂ code₃
    exact TestsBoth.no_and_pair _ _ _ _ _ _ (h.shape_codes pack hs code₁ val)
  obtain ⟨M,hm,mi⟩ := h.origin he
  obtain ⟨ma,_⟩ := h.read_middle corr ha hm mi ea
  obtain ⟨mz,_⟩ := h.last_input pack corr he ec hs.right ez hs.qj hs.ij hm mi
  have dz : A.dst ≠ z' := fun eq => h.eq.fit.run.chain.sep (List.mem_append_left _ hs.right)
    (mem_ids.mpr ⟨_,ha,eq⟩)
  obtain ⟨g,f,ve⟩ := h.combined hm mi ec ma mz dz
    (F := comparisonAnd l r₁) (G := lastBit) (x := x) (y := y) (z' := z') (u := u) v1 code₃
  obtain ⟨te,_⟩ := h.read_middle corr he ht im (ed' ▸ hs.ty)
  obtain ⟨a,b',val⟩ := h.combined ht im hs.conj tc te (ed' ▸ dn) code₂
    (G := joinCodes g f (comparisonAnd l r₁) lastBit) ve
  exact TestsBoth.no_and_split _ _ _ _ _ _ _ _ (h.shape_codes pack hs code₁ val)

end PairTrace
end KnuthNet
