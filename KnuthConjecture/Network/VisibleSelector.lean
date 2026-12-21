import KnuthConjecture.Network.TwoOutputs

set_option autoImplicit false

/-! # Selectors whose two outputs distinguish the quartet -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

structure VisibleSelector (σ : State145) (n : Net) (a : Nat → Nat)
    (u q i j x : Nat) (g t : Box) : Prop extends SelectorForm σ n a u q i j x g t where
  outputs : TwoOutputs n a [u,a i,a j,a q] g t
  unread : u ∉ n.X.map a
  twice : n.d q = 2
  xi : x ≠ i

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem visible_selector (ey : y = j) (sep : SeparateAnd n) :
    VisibleSelector σ n a u q i j x g t := by
  have tj : t.reads j := ey ▸ h.ty
  have mixer := h.direct_mixer ey
  have hx : g.reads x := by
    obtain ⟨l,hl,el⟩ := (h.swap.direct ey).name
    have ne : l ≠ i := fun e => h.qi
      (sep _ h.gate h.conj _ h.prim.input h.arg _ h.old_left (e ▸ hl))
    exact (h.unique_start h.triangle.left h.triangle.left (h.leading hl el ne) (h.starts ey)).2 ▸ hl
  refine ⟨⟨h.independent,h.prim.input,h.old_left,h.swap.old_left,h.qi,h.swap.qi,h.ij,
    h.gate,h.before,h.conj,h.original,h.arg,hx,tj,h.tx,?_,ey ▸ h.xy,
    mixer,?_,(h.second_use (h.starts ey)).1,fun _ => h.only_left ey,h.sole_right ey⟩,
    h.outputs (h.starts ey),h.unread h.triangle,h.twice,h.one.resolve_right (fun ne => ne ey)⟩
  · intro e; have := h.xi; rw [e,h.mark] at this; contradiction
  apply (mixer.options h.fit.run h.qi).resolve_left
  rintro ⟨C,hc,_,andC,cq,ci⟩
  exact h.qi (sep _ hc andC _ h.prim.input cq _ h.old_left ci)

theorem one_direct (sep : SeparateAnd n) : x = i ∨ y = j := by
  by_cases ey : y = j
  · exact .inr ey
  exact .inl (Classical.byContradiction fun ex => by
    rcases h.both ex ey with ⟨hs,he⟩ | ⟨hs,he⟩
    · obtain ⟨_,hh⟩ := h.split hs he
      obtain ⟨_,hc,_,andC,cq,ci⟩ := hh.together
      exact h.qi (sep _ hc andC _ h.prim.input cq _ h.old_left ci)
    obtain ⟨_,hh⟩ := h.swap.split hs he
    obtain ⟨_,hc,_,andC,cq,ci⟩ := hh.together
    exact h.swap.qi (sep _ hc andC _ h.prim.input cq _ h.swap.old_left ci))

end Splice

theorem Obstructed.visible_selector (h : Obstructed σ n a) (sep : SeparateAnd n)
    (hp : ¬AndPorts n) : ∃ u q i j x g t, VisibleSelector σ n a u q i j x g t := by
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
  · exact ⟨_,_,_,_,_,_,_,sp.swap.visible_selector ex sep⟩
  exact ⟨_,_,_,_,_,_,_,sp.visible_selector ey sep⟩

end KnuthNet
