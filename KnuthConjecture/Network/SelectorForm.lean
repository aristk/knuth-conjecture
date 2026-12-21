import KnuthConjecture.Network.DirectFeed

set_option autoImplicit false

/-! # The two direct inputs left by a selector -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

/-- If only two primary names can appear at the AND inputs,
    one AND reads each of them and both read the same XOR. -/
structure SelectorForm (σ : State145) (n : Net) (a : Nat → Nat) (u q i j x : Nat) (g t : Box) : Prop where
  group : IndependentFour σ u (a i) (a j) (a q)
  input : q ∈ n.X
  left : i ∈ n.X
  right : j ∈ n.X
  qi : q ≠ i
  qj : q ≠ j
  ij : i ≠ j
  gate : g ∈ n.G
  other : t ∈ n.G
  first : g.conj = true
  second : t.conj = true
  arg : g.reads q
  control : g.reads x
  partner : t.reads j
  test : t.reads x
  xq : x ≠ q
  xj : x ≠ j
  mixer : Mixer n q i x
  linear : Same σ.Dom (n.port x) (fun v => xor (n.v v q) (n.v v i))
  no_out : q ≠ n.o
  only : ∀ C ∈ n.G, C.reads q → C ≠ g → C.dst = x
  sole : Sole n.G n.o j t

def HasSelector (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  ∃ u q i j x g t, SelectorForm σ n a u q i j x g t

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem selector (ey : y = j) (no : ¬ThreeDirect n) :
    SelectorForm σ n a u q i j x g t := by
  have tj : t.reads j := ey ▸ h.ty
  have mixer := h.direct_mixer ey
  refine ⟨h.independent,h.prim.input,h.old_left,h.swap.old_left,h.qi,h.swap.qi,h.ij,
    h.gate,h.before,h.conj,h.original,h.arg,h.direct_partner ey no,tj,h.tx,?_,ey ▸ h.xy,
    mixer,?_,(h.second_use (h.starts ey)).1,fun _ => h.only_left ey,h.sole_right ey⟩
  · intro e; have := h.xi; rw [e,h.mark] at this; contradiction
  apply (mixer.options h.fit.run h.qi).resolve_left
  rintro ⟨C,hc,_,andC,_,ci⟩
  exact no ⟨q,h.prim.input,i,h.old_left,j,h.swap.old_left,h.qi,h.swap.qi,h.ij,
    ⟨_,h.gate,h.conj,h.arg⟩,⟨_,hc,andC,ci⟩,⟨_,h.before,h.original,tj⟩⟩

theorem classify (no : ¬ThreeDirect n) : HasSelector σ n a := by
  by_cases ey : y = j
  · exact ⟨_,_,_,_,_,_,_,h.selector ey no⟩
  by_cases ex : x = i
  · exact ⟨_,_,_,_,_,_,_,h.swap.selector ex no⟩
  exfalso
  apply no
  rcases h.both ex ey with ⟨hs,he⟩ | ⟨hs,he⟩
  · obtain ⟨_,hh⟩ := h.split hs he
    exact hh.triple
  obtain ⟨_,hh⟩ := h.swap.split hs he
  exact hh.triple

end Splice

theorem AtAnd.selector (h : AtAnd σ τ n a q g p b) (hd : n.d q = 2) (no : ¬ThreeDirect n) :
    HasSelector σ n a := by
  obtain ⟨_,_,_,rep⟩ := h.repeat hd
  obtain ⟨_,_,_,_,_,_,_,sp⟩ := rep.some_splice
  exact sp.classify no

end KnuthNet
