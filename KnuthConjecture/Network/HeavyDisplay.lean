import KnuthConjecture.Network.HeavyOutside

set_option autoImplicit false

/-! # The linked triangle at potential twenty -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality

open Heavy

variable {σ : State145} {n : Net} {a : Nat → Nat} {W : List Nat} {u q s : Nat}

theorem ReadTriangle.twenty (h : ReadTriangle σ n a W u q s) (hp : phi11 σ = 20)
    (hd : σ.Fp.length = 6) (ib : Below BalanceStep σ) (ip : Below PortStep σ) :
    HasDirect σ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨τ,hs⟩ := h.merge
  obtain ⟨η,ht⟩ := h.swap.merge
  have ha := h.balanced_after hs ib ip hn
  have pair := hs.pair ht ha (h.swap.balanced_after ht ib ip hn)
  obtain ⟨ρ,he⟩ := hs.outside (by omega) hn pair
  have hl : W.length = 5 := by
    have := h.perm.length_eq
    rw [phi11,h.inst.noAux] at hp
    simp only [List.length_cons] at *
    omega
  obtain ⟨L,hr,sub,either⟩ := hs.parity hn pair ha hl (by have := hs.rank; omega)
  obtain ⟨T,hw,hl',order⟩ := h.order hs hr sub (by omega)
  have cost := h.price
  have span := h.span.length
  obtain ⟨G,v,o,H⟩ := h.unfolded (by unfold Net.surplus; unfold Net.price at cost; omega)
  have size : n.price ≤ 14 := by omega
  have out := slice H h.left size he.cut he.answer
  have inside := slice H h.left size hs.cut (fun _ hx => hs.answer hx)
  have nt : T.length = 5 := hw.length_eq.symm.trans hl
  have rel := hr.perm (hl'.cons _)
  let R := ((n.X.erase q).erase s).map a
  change R.Perm T ∨ R.Perm T.tail at order
  have covers : R ⊆ T := order.elim (fun p => p.subset)
    (fun p => fun _ m => (List.tail_sublist _).subset (p.subset m))
  obtain ⟨K,subK,⟨w⟩⟩ := signed_five h H he hs ha (by have := he.rank;omega)
    hw nt rel (.refl R) covers
  rcases either with d|d
  · rw [d] at w
    have := out.charge w (three _ subK)
    omega
  rw [d,← nt,List.take_length] at rel
  rw [d] at w
  have perm : τ.Re.Perm (a s :: T) := hs.real.symm ▸ hw.cons _
  have dim : τ.Fp.length = 5 := by have := hs.rank;omega
  rcases order with ex|ex
  · obtain ⟨p,hp⟩ := signed_six H hs ha dim perm rel nt (data_perm h ex) (.inr rfl)
    rcases hp with ⟨e,_⟩|⟨_,⟨m⟩⟩
    · have := congrArg List.length e
      simp at this
    exact full inside m
  cases T with
  | nil => contradiction
  | cons i T =>
    have swap : (a s :: i :: T).Perm (i :: a s :: T) := List.Perm.swap _ _ _
    have size : (a s :: T).length = 5 := nt
    obtain ⟨p,hp⟩ := signed_six H hs ha dim (perm.trans swap) (rel.perm swap)
      size (data_perm h ex) (.inl rfl)
    rcases hp with ⟨_,⟨m⟩⟩|⟨e,_⟩
    · exact clash inside out m w (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|e
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (subK e))
    have := congrArg List.length e
    simp at this

#print axioms ReadTriangle.twenty

end KnuthNet
