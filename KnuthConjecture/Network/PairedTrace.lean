import KnuthConjecture.Network.PairedShape

set_option autoImplicit false

/-! # No comparison position remains outside the two shifted inputs -/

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

theorem paired_twice (pack : Packed n) (hp : PairedAt k A x y) : k.d x = 2 ∧ k.d y = 2 := by
  obtain ⟨ha,ac,hx,hy,ne,ax,ay⟩ := hp
  apply (h.smaller.same_degree ha ac hx hy ne ax ay).resolve_left
  rintro ⟨dx,dy⟩
  obtain ⟨_,_,_,hc⟩ := h.smaller.block hx ha ac ax
  obtain ⟨_,_,_,hf⟩ := hc.private_four dx hy ne.symm ay dy
  exact h.no_four pack hf

theorem corrected (pack : Packed n) (hp : PairedAt k A x y) :
    TwoCorrections n q r x y := by
  obtain ⟨dx,dy⟩ := h.paired_twice pack hp
  obtain ⟨ha,ac,hx,hy,ne,ax,ay⟩ := hp
  exact ⟨h.repeated_corrected pack hx ⟨_,ha,ac,ax⟩ (by omega),
    h.repeated_corrected pack hy ⟨_,ha,ac,ay⟩ (by omega),ne⟩

theorem paired_shape (pack : Packed n) : ∃ u x y z' c e A B, PairedShape τ k a u x y z' c e A B := by
  have uniq : UniquePair k := by
    intro A B x y z' hp ht
    have hc := h.corrected pack ht
    exact ((h.corrected pack hp).only h.toBranchRow hc.right).resolve_left hc.ne.symm |>.symm
  apply Classical.byContradiction
  intro no
  apply h.paired_gate pack
  intro A ha ac x hx ax y hy ay
  apply Classical.byContradiction
  intro ne
  have hp : PairedAt k A x y := ⟨ha,ac,hx,hy,ne,ax,ay⟩
  obtain ⟨_,_,_,hc⟩ := h.smaller.block hx ha ac ax
  obtain ⟨_,_,_,rep⟩ := hc.repeat (h.paired_twice pack hp).1
  obtain ⟨_,_,_,_,_,_,_,sp⟩ := rep.some_splice
  obtain ⟨_,_,_,_,shape⟩ := sp.shape hp uniq
  exact no ⟨_,_,_,_,_,_,_,_,shape⟩

theorem same_internal (corr : TwoCorrections n q r x y) (ha : A ∈ k.G)
    (he : e ∈ n.U ++ ids n.G) (ef : merged f i j e = some A.dst) : e = A.dst := by
  obtain ⟨_,_,_,_,_,_,_,_,_,abs⟩ := corr.rows h.toBranchRow
  rcases List.mem_append.mp he with hu | hd
  · have aux := (h.common hu ef).1
    exact (h.optimal.run.chain.sep aux (mem_ids.mpr ⟨_,h.gates ▸ ha,rfl⟩)).elim
  obtain ⟨C,hc,rfl⟩ := mem_ids.mp hd
  obtain ⟨_,_,ea,eb,_⟩ := h.trace.image h.run.chain h.diff h.zero hc
    (fun e => abs (e.refs hc _))
  have ed : f C.dst = some C.dst := by simpa [Box.step,ea,eb] using h.trace.action _ hc
  have ne : C.dst ≠ j := fun e => h.fit.run.chain.sep (List.mem_append_left _ h.right)
    (mem_ids.mpr ⟨_,hc,e⟩)
  simpa [merged,ed,replaceName,ne] using ef

theorem last_input (pack : Packed n) (corr : TwoCorrections n q r x y)
    (ha : A ∈ k.G) (ac : A.conj = true) (hz : z' ∈ k.X) (az : A.reads z')
    (nx : x ≠ z') (ny : y ≠ z') (hc : C ∈ n.G) (im : C.image (merged f i j) = some A) :
    C.reads z' ∧ merged f i j z' = some z' := by
  obtain ⟨l,cl,lz⟩ := Box.reads.preimage im az
  rcases (h.primary_route pack hc im ha ac cl hz lz).2 with ⟨rfl,_⟩ | he
  · exact ⟨cl,lz⟩
  exact ((corr.only h.toBranchRow ⟨l,he⟩).elim nx.symm ny.symm).elim

theorem pair_encoding (pack : Packed n) (hp : PairedAt k A x y) :
    ∃ l r' : Bool, Same σ.Dom (n.port A.dst) (fun v =>
      xor l (xor (difference a i j b v) (signBit σ v (a x))) &&
      xor r' (xor (difference a i j b v) (signBit σ v (a y)))) := by
  have corr := h.corrected pack hp
  obtain ⟨ha,ac,hx,hy,ne,ax,ay⟩ := hp
  obtain ⟨s,t,l,r,hs,ht,val⟩ := h.pair_bits pack ha ac hx hy ne ax ay
  rw [hs.mpr corr.left,ht.mpr corr.right] at val
  exact ⟨_,_,by simpa only [Bool.and_true] using val⟩

end PairTrace
end KnuthNet
