import KnuthConjecture.Network.NewPair

set_option autoImplicit false

/-! # The selector obstruction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {q i j p : Nat} {t : Sig} {b : Bool}
    {f : Wiring} {g A B : Box} {u w c e : Nat} {H : Program}

namespace FrontStop
variable (h : FrontStop σ τ n a q t p b g H m f k)
include h

theorem no_direct_shape (no : ¬LA k) (shape : PairedShape τ k a u i j w e w A B)
    (sole : Sole k.G k.o e B) : False := by
  obtain ⟨left,right⟩ := h.new_both no shape.pair
  have count := sole.bound h.eq.fit.run.chain shape.gate
    (h.eq.opt.different (nonconstant h.face.clean (by have := h.high;omega)) _ shape.gate)
  have last := h.new_feed shape.gate shape.conj shape.right shape.ty
    (.inr ⟨e,shape.tx,shape.xy,count⟩)
  rcases h.two left right last with e | e | e
  · exact shape.pair.2.2.2.2.1 e
  · exact shape.qj e
  exact shape.ij e

theorem separate (no : ¬LA k) : SeparateAnd k := by
  intro A ha ac i hi ai j hj aj
  apply Classical.byContradiction
  intro ne
  have pa : PairedAt k A i j := ⟨ha,ac,hi,hj,ne,ai,aj⟩
  obtain ⟨_,_,_,hc⟩ := (h.obstructed no).block hi ha ac ai
  obtain ⟨_,_,_,rep⟩ := hc.repeat (h.twice no pa).1
  obtain ⟨_,x,y,_,_,l,r,sp⟩ := rep.some_splice
  by_cases ey : r = y
  · have sh := sp.direct_shape pa ey
    rw [ey] at sh
    exact h.no_direct_shape no sh (sp.control_sole pa ey)
  by_cases ex : l = x
  · have sh := sp.swap.direct_shape pa ex
    rw [ex] at sh
    exact h.no_direct_shape no sh (sp.swap.control_sole pa ex)
  rcases sp.both ex ey with ⟨hs,he⟩|⟨hs,he⟩
  · obtain ⟨_,hh⟩ := sp.split hs he
    obtain ⟨_,pb,pc,ne⟩ := hh.duplicate
    exact ne (h.same_gate no pb pc)
  obtain ⟨_,hh⟩ := sp.swap.split hs he
  obtain ⟨_,pb,pc,ne⟩ := hh.duplicate
  exact ne (h.same_gate no pb pc)

end FrontStop

#print axioms FrontStop.separate

/-! ## Tracking both uses of the control bit in a blocked selector -/

structure ClosedSelector (σ : State145) (n : Net) (a : Nat → Nat)
    (u i j w c : Nat) (A B : Box) : Prop extends VisibleSelector σ n a u i j w c A B where
  separate : SeparateAnd n
  off : c ≠ n.o
  readers : ∀ D ∈ n.G, D.reads c → D = A ∨ D = B

theorem Splice.closed (h : Splice σ τ n m k a q g p b f u i j A B w e)
    (ej : e = j) (sep : SeparateAnd n) : ClosedSelector σ n a u q i j w g A := by
  refine ⟨h.visible_selector ej sep,sep,h.out h.xi,?_⟩
  intro C hc cw
  rcases h.reader hc cw h.xi with h' | eq | st | fin
  · exact .inl h'
  · exact .inr eq.1
  · exact (h.fit.run.chain.no_loop hc
      ((h.unique_start h.triangle.left h.triangle.left (h.starts ej) (.inl st)).2 ▸ cw)).elim
  exact (h.direct_out (h.starts ej) ej (fin.absorb _)).elim

theorem Obstructed.closed_selector (h : Obstructed σ n a) (sep : SeparateAnd n)
    (hp : ¬AndPorts n) : ∃ u i j w c A B, ClosedSelector σ n a u i j w c A B := by
  apply Classical.byContradiction
  intro no
  apply hp
  intro g hg hc q hq harg
  refine ⟨?_,fun _ hr gr => sep _ hg hc _ hr gr _ hq harg⟩
  obtain ⟨_,_,_,ha⟩ := h.block hq hg hc harg
  apply ha.degree.resolve_right
  intro hd
  obtain ⟨_,_,_,rep⟩ := ha.repeat hd
  obtain ⟨_,_,_,_,_,_,_,sp⟩ := rep.some_splice
  apply no
  rcases sp.one_direct sep with ex | ey
  · exact ⟨_,_,_,_,_,_,_,sp.swap.closed ex sep⟩
  exact ⟨_,_,_,_,_,_,_,sp.closed ey sep⟩

structure BlockSelector (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (u i j w c : Nat) (A B : Box) : Prop
    extends FrontStop σ τ n a q t p b g H m f k where
  sel : ClosedSelector τ k a u i j w c A B

theorem FrontStop.switch (h : FrontStop σ τ n a q t p b g H m f k) (no : ¬LA k) :
    ∃ u i j w c A B, BlockSelector σ τ n a q t p b g H m f k u i j w c A B := by
  obtain ⟨_,_,_,_,_,_,_,sel⟩ := (h.obstructed no).closed_selector (h.separate no) (h.not_ports no)
  exact ⟨_,_,_,_,_,_,_,h,sel⟩

end KnuthNet
