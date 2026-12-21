import KnuthConjecture.Network.ComparisonPaths

set_option autoImplicit false

/-! # Two outputs suffice to observe an isolated quartet -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e l s : Nat} {C E : Box}

def TwoOutputs (n : Net) (a : Nat → Nat) (W : List Nat) (g t : Box) : Prop :=
  ∃ P : Nat → Prop,
    (∀ L ∈ n.R, ∀ i ∈ L, P i → ∀ j ∈ L, P j) ∧ ¬P n.o ∧
    (∀ l ∈ n.X, a l ∈ W → P l) ∧
    (∀ C ∈ n.G, ¬P C.dst → ∀ l, C.reads l → P l → C = g ∨ C = t)

namespace Splice
variable (h : Splice σ τ n m k a q g p b f u i j t A x y)
include h

theorem outputs (hs : StartFeed n f q i c) : TwoOutputs n a [u,a i,a j,a q] g t := by
  have out := h.second_use hs
  refine ⟨inside f q i j,h.within_rows hs,?_,?_,?_⟩
  · rintro (e | ei | ej)
    · exact out.1 e.symm
    · exact h.out ei rfl
    exact h.swap.out ej rfl
  · intro l hl hit
    have inj {r} (hr : r ∈ n.X) := h.reads.injective h.opt h.varies hl hr
    simp at hit
    rcases hit with e | e | e | e
    · exact (h.unread h.triangle (List.mem_map.mpr ⟨_,hl,e⟩)).elim
    · exact .inr (.inl (inj h.old_left e ▸ h.ident))
    · exact .inr (.inr (inj h.swap.old_left e ▸ h.swap.ident))
    exact .inl (inj h.prim.input e)
  intro C hc nc l cl pl
  rcases pl with rfl | ei | ej
  · exact .inl (Classical.byContradiction fun ne => nc (.inr (.inl (out.2.1 C hc cl ne))))
  · rcases h.left_input hc cl ei with e | e | e
    · exact .inl e
    · exact .inr e
    exact (nc (.inr (.inl e))).elim
  rcases h.swap.left_input hc cl ej with e | e | e
  · exact .inl e
  · exact .inr e
  exact (nc (.inr (.inr e))).elim

end Splice

theorem PrivateFour.outputs (h : PrivateFour σ n a q r i j g t)
    (he : Equality σ n a) : TwoOutputs n a [a r,a i,a j,a q] g t := by
  have nv := nonconstant he.inst (by have := he.price;omega)
  obtain ⟨rq,sq⟩ := Net.private_reader h.mem₁ h.degree₁ h.gate h.gq
  obtain ⟨rr,sr⟩ := Net.private_reader h.mem₂ h.degree₂ h.gate h.gr
  obtain ⟨ri,si⟩ := Net.private_reader h.mem₃ h.degree₃ h.other h.ti
  obtain ⟨rj,sj⟩ := Net.private_reader h.mem₄ h.degree₄ h.other h.tj
  refine ⟨fun l => l ∈ [q,r,i,j],?_,?_,?_,?_⟩
  · intro L hl x hx hit
    have hm := List.mem_flatten.mpr ⟨_,hl,hx⟩
    simp at hit
    grind
  · simp [Ne.symm sq.out,Ne.symm sr.out,Ne.symm si.out,Ne.symm sj.out]
  · intro x hx hit
    have inj {l} (hl : l ∈ n.X) := he.reads.injective he.opt nv hx hl
    simp at hit ⊢
    rcases hit with e | e | e | e
    · exact .inr (.inl (inj h.mem₂ e))
    · exact .inr (.inr (.inl (inj h.mem₃ e)))
    · exact .inr (.inr (.inr (inj h.mem₄ e)))
    exact .inl (inj h.mem₁ e)
  intro C hc _ x cx hit
  simp at hit
  rcases hit with rfl | rfl | rfl | rfl
  · exact .inl (sq.only _ hc cx)
  · exact .inl (sr.only _ hc cx)
  · exact .inr (si.only _ hc cx)
  exact .inr (sj.only _ hc cx)

end KnuthNet
