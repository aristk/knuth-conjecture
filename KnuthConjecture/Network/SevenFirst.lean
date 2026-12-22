import KnuthConjecture.Network.SevenPair

set_option autoImplicit false

/-! # The first blocking restriction on five independent inputs -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {α : Type} {L R T : List (α → Bool)} {a b c d f : α → Bool}

theorem changed_price (h : Moves f L) (ex : Exposes f L)
    (len : 2 ≤ L.length) (hp : L.Perm (a :: b :: R)) :
    Restriction.Lower f (pair xor a b :: b :: R) L.length := by
  let s := pair xor a b
  have eq : L.length = (s :: b :: R).length := hp.length_eq
  have l := len
  rw [eq] at l ⊢
  apply by_tree (h.essential.changes (by omega)) l (changed_essential h hp).missing
  have head {d V} (pm : (b :: R).Perm (d :: V)) :
      Join f s d V ((s :: b :: R).length - 1) := by
    rcases first_split pm with ⟨rfl,p⟩|⟨U,hu,tu⟩
    · exact (sum_self h ex hp).perm p
    exact (sum_other h ex (hp.trans ((hu.cons _).cons _))).perm tu.symm
  intro t u T pm
  rcases first_or_rest pm with ⟨rfl,p⟩|⟨rfl,p⟩|⟨V,p,rest⟩
  · exact head p
  · exact (head p).swap
  apply Join.perm _ rest.symm
  rcases first_or_rest p with ⟨rfl,e⟩|⟨rfl,e⟩|⟨W,e,pe⟩
  · exact (repeated_other h ex (hp.trans ((e.cons _).cons _))).swap
  · exact repeated_other h ex (hp.trans ((e.cons _).cons _))
  exact (untouched h ex (hp.trans ((e.cons _).cons _))).perm (pe.symm.cons _)

theorem one_extra (h : Moves f L) (ex : Exposes f L) (len : 2 ≤ L.length) :
    Restriction.Lower f L (L.length+1) :=
  by_change len ex (fun _ _ _ => changed_price h ex len)

open TableSearch

/-- After fixing x at e, the value does not depend on y. -/
def Blocks (F : Sig) (x : Nat) (e : Bool) (R : List Nat) :=
  ∀ s t, s x = e → t x = e → (∀ j ∈ R, s j = t j) → F s = F t

variable {F : Sig} {B : List Nat}

structure Fast (F : Sig) (B : List Nat) : Prop where
  len : B.length = 5
  cheap : ∃ D s v U G o, Active D s U G v o ∧
    Nonempty (Model D s v U F (B.map coord)) ∧ G.length ≤ 5

theorem Fast.block (fast : Fast F B) (h : Moves F (B.map coord)) :
    ∃ x y R e, B.Perm (x :: y :: R) ∧ Blocks F x e R := by
  apply Classical.byContradiction
  intro no
  have l : (B.map coord).length = 5 := by rw [List.length_map,fast.len]
  obtain ⟨D,s,v,U,G,o,act,⟨m⟩,le⟩ := fast.cheap
  suffices ex : Exposes F (B.map coord) by
    have := (one_extra h ex (by omega)).cost act.chain act.sound act.result act.nd m
    omega
  intro a b R hp e
  apply Classical.byContradiction
  intro stuck
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr List.mem_cons_self)
  have p := (((List.perm_cons_erase hy).map coord).symm.trans hp).cons_inv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (p.mem_iff.mpr List.mem_cons_self)
  have t := (((List.perm_cons_erase hx).map coord).symm.trans p).cons_inv
  refine no ⟨x,y,_,e,((List.perm_cons_erase hy).trans
    ((List.perm_cons_erase hx).cons _)).trans (.swap _ _ _),?_⟩
  intro s u hs hu eq
  apply Classical.byContradiction
  intro ne
  refine stuck ⟨s,u,hs,hu,?_,ne⟩
  intro d hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (t.mem_iff.mpr hd)
  exact eq _ hj

#print axioms Fast.block

end KnuthNet.Seven
