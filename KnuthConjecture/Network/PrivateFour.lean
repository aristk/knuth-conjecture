import KnuthConjecture.Network.CorrectedPorts

set_option autoImplicit false

/-! # A private primary pair determines a second private pair -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e s : Nat} {C E : Box} {l : Net}

theorem _root_.KnuthChart.NegativeFour.single (h : NegativeFour σ u i j q)
    (hz : Shift σ z) (hu : z u = false) (hj : z j = false) (hq : z q = false) : z i = false := by
  have eq := h _ (dom_translate (base σ) hz)
  have old := h _ (base σ)
  simp only [signBit,xorDir,hu,hj,hq,Bool.xor_false] at eq old
  rw [← old] at eq
  have aux (a b c d : Bool) (e : xor (xor a (xor b c)) d = xor (xor a b) d) : c = false := by
    have eq := Bool.xor_right_inj.mp (Bool.xor_left_inj.mp e)
    exact Bool.xor_right_inj.mp (eq.trans (Bool.xor_false b).symm)
  exact aux _ _ _ _ eq


namespace JoinedFace
variable (h : JoinedFace σ τ n m l k a q r g p b f)
include h

theorem private_left (hm : Mounted τ k a u i j) : n.d i = 1 := by
  obtain ⟨_,_,ht,hc,ti,_⟩ := h.pair hm
  obtain ⟨hi,iq,ir,_⟩ := h.old hm.left
  have hj := (h.old hm.right).1
  obtain ⟨_,_,_,ha⟩ := h.toObstructed.block hi ht hc ti
  apply ha.degree.resolve_right
  intro hd
  obtain ⟨_,_,_,rep⟩ := ha.repeat hd
  obtain ⟨v,_,_,_,_,_,_,sp⟩ := rep.some_splice
  obtain ⟨z,hz,zi,_,rest⟩ := sp.independent.third
  have zero (l) (hl : l ∈ n.X) (ne : i ≠ l) : z (a l) = false :=
    rest _ (h.read_real (List.mem_map_of_mem hl))
      (fun e => ne (h.reads.injective h.opt h.varies hi hl e.symm))
      (fun e => sp.unread sp.triangle (List.mem_map.mpr ⟨_,hl,e⟩))
  exact Bool.false_ne_true (((h.participants hm).negative.single hz (zero r h.other ir)
    (zero j hj (fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)))
    (zero q h.prim.input iq)).symm.trans zi)

end JoinedFace

structure PrivateFour (σ : State145) (n : Net) (a : Nat → Nat) (q r i j : Nat) (g t : Box) : Prop where
  group : IndependentFour σ (a r) (a i) (a j) (a q)
  mem₁ : q ∈ n.X
  mem₂ : r ∈ n.X
  mem₃ : i ∈ n.X
  mem₄ : j ∈ n.X
  nd : [q,r,i,j].Nodup
  degree₁ : n.d q = 1
  degree₂ : n.d r = 1
  degree₃ : n.d i = 1
  degree₄ : n.d j = 1
  gate : g ∈ n.G
  other : t ∈ n.G
  conj : g.conj = true
  second : t.conj = true
  gq : g.reads q
  gr : g.reads r
  ti : t.reads i
  tj : t.reads j

theorem AtAnd.private_four (h : AtAnd σ τ n a q g p b) (hq : n.d q = 1)
    (hr : r ∈ n.X) (ne : r ≠ q) (gr : g.reads r) (hd : n.d r = 1) :
    ∃ i j t, PrivateFour σ n a q r i j g t := by
  obtain ⟨_,_,_,_,hj⟩ := h.join_face hq hr ne gr hd
  obtain ⟨_,_,_,i,j,hm⟩ := h.mounted hj.eq
  obtain ⟨_,t,ht,hc,ti,tj⟩ := hj.pair hm
  obtain ⟨hi,iq,ir,_⟩ := hj.old hm.left
  obtain ⟨hh,jq,jr,_⟩ := hj.old hm.right
  have ij : i ≠ j := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  exact ⟨i,j,t,hj.participants hm,h.prim.input,hr,hi,hh,by simp [Ne.symm ne,Ne.symm iq,
    Ne.symm ir,Ne.symm jq,Ne.symm jr,ij],hq,hd,hj.private_left hm,hj.private_left hm.swap,
    h.gate,ht,h.conj,hc,h.arg,gr,ti,tj⟩

end KnuthNet
