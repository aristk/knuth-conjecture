import KnuthConjecture.Network.ControlPhases

set_option autoImplicit false

/-! # Reading both selector outputs in the original network -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

theorem Box.on_signals {D : Domain} {V : Values}
    (h : g.ok D V) (hc : g.conj = true) (ha : g.reads x) (hb : g.reads y) (ne : x ≠ y)
    (hx : Same D (wire V x) l) (hy : Same D (wire V y) t) :
    ∃ a b : Bool, Same D (wire V g.dst) (fun v => xor a (l v) && xor b (t v)) := by
  obtain ⟨a,b,c,hm⟩ := Box.and_phases h hc ha hb ne
  obtain ⟨d,hd⟩ := hx.phase
  obtain ⟨e,he⟩ := hy.phase
  refine ⟨xor a d,xor b e,Same.of_phase (b := c) fun v hv => ?_⟩
  simp only [wire] at hd he ⊢
  rw [hm v hv,hd v hv,he v hv,Bool.xor_assoc,Bool.xor_assoc b]


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem and_code (hc : C ∈ n.G) (im : C.image (merged f i j) = some A) (ac : A.conj = true)
    (cx : C.reads e) (cy : C.reads α) (ex : merged f i j e = some x) (ey : merged f i j α = some y)
    (ne : x ≠ y) (hx : Same σ.Dom (n.port e) l) (hy : Same σ.Dom (n.port α) t) :
    ∃ a b : Bool, Same σ.Dom (n.port A.dst) (fun v => xor a (l v) && xor b (t v)) := by
  obtain ⟨_,_,eq,conj⟩ := Box.of_image im
  rw [← eq]
  exact Box.on_signals (h.fit.run.sound _ hc) (conj.trans ac) cx cy
    (fun e => ne (Option.some.inj (ex.symm.trans (e ▸ ey)))) hx hy

theorem control_value (pack : Packed n) (hs : VisibleSelector τ k a u x y z' c A B)
    (hy : c ∈ k.Y) (ne : a i ∉ [u,a y,a z',a x])
    (hc : C ∈ n.G) (im : C.image (merged f i j) = some A)
    (ce : C.reads e) (ec : merged f i j e = some c) :
    e ∈ n.Y ∧ Same σ.Dom (n.port e) (fun v => xor (n.v v x) (n.v v y)) := by
  obtain ⟨l,cl,lx⟩ := Box.reads.preimage im hs.arg
  obtain ⟨d,hd,corr,ph⟩ := h.input_phase pack hc im hs.gate hs.first cl hs.input lx
  obtain rfl := hd (by rw [hs.twice];decide)
  have cr : Corrected n q r x := ⟨l,corr rfl⟩
  obtain ⟨s,r,aux,vj⟩ := h.control_phase pack cr hy hs.input hs.left hs.linear
    (h.fit.run.chain.cover _ (ce.refs hc _)) ec
  obtain ⟨a₁,b₁,jg⟩ := h.and_code hc im hs.first cl ce lx ec hs.xq.symm ph vj
  obtain ⟨E,he,im'⟩ := h.origin hs.other
  obtain ⟨l',el,lz⟩ := Box.reads.preimage im' hs.partner
  obtain ⟨α,ea,ac⟩ := Box.reads.preimage im' hs.test
  obtain ⟨d',_,_,ph'⟩ := h.input_phase pack he im' hs.other hs.second el hs.right lz
  obtain ⟨s',r',_,vk⟩ := h.control_phase pack cr hy hs.input hs.left hs.linear
    (h.fit.run.chain.cover _ (ea.refs he _)) ac
  obtain ⟨a₂,b₂,kg⟩ := h.and_code he im' hs.second el ea lz ac hs.xj.symm ph' vk
  have tests : TestsBoth (selectorJ a₁ b₁ s r) (selectorK a₂ b₂ s' r' d') :=
    h.tests hs.group ne hs.outputs (by simpa only [Bool.and_true,encodes,selectorJ] using jg) kg
  obtain ⟨rfl,rfl⟩ := tests.selector
  have norm (d e : Bool) : controlBit false false d e = e := by cases d <;> simp [controlBit]
  simp only [norm] at vj
  exact ⟨aux rfl,vj.trans ((h.signed_input (h.before hs.input).1).xor
    (h.signed_input (h.before hs.left).1)).symm⟩

end PairTrace
end KnuthNet
