import KnuthConjecture.Network.PrivateCodes

set_option autoImplicit false

/-! # Classifying the remaining pair of direct AND arguments -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

def PairedAt (n : Net) (g : Box) (q i : Nat) : Prop :=
  g ∈ n.G ∧ g.conj = true ∧ q ∈ n.X ∧ i ∈ n.X ∧ q ≠ i ∧ g.reads q ∧ g.reads i

def UniquePair (n : Net) : Prop :=
  ∀ g t q i j, PairedAt n g q i → PairedAt n t q j → i = j

structure PairedShape (σ : State145) (n : Net) (a : Nat → Nat) (u q i j x y : Nat)
    (g t : Box) : Prop where
  group : IndependentFour σ u (a i) (a j) (a q)
  unread : u ∉ n.X.map a
  pair : PairedAt n g q i
  right : j ∈ n.X
  qj : q ≠ j
  ij : i ≠ j
  output : TwoOutputs n a [u,a i,a j,a q] g t
  mixer : Mixer n q i x
  gate : t ∈ n.G
  conj : t.conj = true
  tx : t.reads x
  ty : t.reads y
  xy : x ≠ y
  route : y = j ∨ (∃ C ∈ n.G, C.dst = x ∧ C.conj = true ∧ C.reads q ∧ C.reads i) ∧
    (∃ B ∈ n.G, B.conj = true ∧ B.dst = y ∧ B.reads g.dst ∧ B.reads j)

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem direct_shape (hr : PairedAt n g q r) (ey : y = j) :
    PairedShape σ n a u q i j x y g t := by
  obtain ⟨_,_,_,hr,ne,_,gr⟩ := hr
  have ef := h.trace.identity r (by
    rw [h.trace.inputs]
    exact mem_omit.mpr ⟨hr,by simp [Ne.symm ne]⟩)
  have rg : g.receives f r := gr.elim (fun a => .inl (a ▸ ef)) (fun a => .inr (a ▸ ef))
  have eq := Box.receives.eq h.arg h.mark rg (h.swap.direct ey)
  exact ⟨h.independent,h.unread h.triangle,⟨h.gate,h.conj,h.prim.input,h.old_left,h.qi,h.arg,eq ▸ gr⟩,
    h.swap.old_left,h.swap.qi,h.ij,h.outputs (h.starts ey),h.direct_mixer ey,
    h.before,h.original,h.tx,h.ty,h.xy,.inl ey⟩

end Splice

theorem SplitFeed.shape (h : SplitFeed σ τ n m k a q g p b f u i j t A x y B)
    (hr : PairedAt n g q r) (uniq : UniquePair n) : PairedShape σ n a u q i j x y g t := by
  obtain ⟨C,hc,_,andC,cq,ci⟩ := h.together
  have hc' : PairedAt n C q i := ⟨hc,andC,h.prim.input,h.old_left,h.qi,cq,ci⟩
  have eq := uniq _ _ _ _ _ hr hc'
  exact ⟨h.independent,h.unread h.triangle,eq ▸ hr,h.swap.old_left,h.swap.qi,h.ij,h.outputs h.start,h.mixer,
    h.before,h.original,h.tx,h.ty,h.xy,.inr ⟨h.together,_,h.feeder,h.final_and,h.dst,h.first,h.second⟩⟩

theorem Splice.shape (h : Splice σ τ n m k a q g p b f u i j t A x y)
    (hr : PairedAt n g q r) (uniq : UniquePair n) :
    ∃ i j x y, PairedShape σ n a u q i j x y g t := by
  by_cases ey : y = j
  · exact ⟨_,_,_,_,h.direct_shape hr ey⟩
  by_cases ex : x = i
  · exact ⟨_,_,_,_,h.swap.direct_shape hr ex⟩
  rcases h.both ex ey with ⟨hs,he⟩ | ⟨hs,he⟩
  · obtain ⟨_,hh⟩ := h.split hs he
    exact ⟨_,_,_,_,hh.shape hr uniq⟩
  obtain ⟨_,hh⟩ := h.swap.split hs he
  exact ⟨_,_,_,_,hh.shape hr uniq⟩

end KnuthNet
