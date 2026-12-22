import KnuthConjecture.Network.SevenMove

set_option autoImplicit false

/-! # The four possible positions of a pair after an XOR substitution -/

namespace KnuthNet.Seven

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {α : Type} {L R T : List (α → Bool)} {a b c d f : α → Bool}
variable {k : Nat} (h : Moves f L) (ex : Exposes f L)
include h ex

/-- The new bit a+b and the old bit b. -/
theorem sum_self (hp : L.Perm (a :: b :: R)) : Join f (pair xor a b) b R k := by
  apply reject (ex _ _ _ hp)
  intro det
  obtain ⟨x,y,_,fix,ne⟩ := h [b] (a :: R) (hp.trans (.swap _ _ _)) (by simp) (by simp)
  apply ne
  apply det
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · simp [pair,fix a (by simp)]
  exact fix t (List.mem_cons_of_mem _ m)

/-- The new bit a+b and an untouched bit c. -/
theorem sum_other (hp : L.Perm (a :: b :: c :: R)) :
    Join f (pair xor a b) c (b :: R) k := by
  have pm := hp.trans ((List.Perm.swap _ _ _).cons a)
  apply reject (ex _ _ _ pm)
  intro det
  obtain ⟨x,y,chg,fix,ne⟩ := h [a,c] (b :: R) pm (by simp) (by simp)
  apply ne
  apply det
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · exact xor_kept (xor_ne_left (chg a (by simp)) (fix b (by simp))) (chg c (by simp))
  exact fix _ m

/-- The repeated input b and c. Block at b, keeping a+b fixed. -/
theorem repeated_other (hp : L.Perm (a :: b :: c :: R)) :
    Join f c b (pair xor a b :: R) k := by
  have pm : L.Perm (c :: b :: a :: R) :=
    ((hp.trans (List.perm_middle (a := c) (l₁ := [a,b]))).trans
      ((List.Perm.swap _ _ _).cons _))
  apply reject
  · intro s
    obtain ⟨x,y,bx,by',fix,ne⟩ := ex _ _ _ pm s
    refine ⟨x,y,bx,by',?_,ne⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|m
    · simp [pair,bx,by',fix a (by simp)]
    exact fix t (List.mem_cons_of_mem _ m)
  intro det
  obtain ⟨x,y,chg,fix,ne⟩ := h [a,b,c] R hp (by simp) (by simp)
  apply ne
  apply det
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · exact xor_kept (chg c (by simp)) (chg b (by simp))
  rcases List.mem_cons.mp m with rfl|m
  · exact xor_kept (chg a (by simp)) (chg b (by simp))
  exact fix _ m

/-- Neither bit of the pair was involved in the substitution. -/
theorem untouched (hp : L.Perm (a :: b :: c :: d :: R)) :
    Join f c d (pair xor a b :: b :: R) k := by
  have pm : L.Perm (c :: d :: a :: b :: R) :=
    hp.trans ((List.perm_append_comm (l₁ := [a,b]) (l₂ := [c,d])).append_right R)
  apply reject
  · intro s
    obtain ⟨x,y,bx,by',fix,ne⟩ := ex _ _ _ pm s
    refine ⟨x,y,bx,by',?_,ne⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|m
    · rw [pair,pair,fix a (by simp),fix b (by simp)]
    exact fix t (List.mem_cons_of_mem _ m)
  intro det
  obtain ⟨x,y,chg,fix,ne⟩ := h [c,d] (a :: b :: R) pm (by simp) (by simp)
  apply ne
  apply det
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · exact xor_kept (chg c (by simp)) (chg d (by simp))
  rcases List.mem_cons.mp m with rfl|m
  · rw [pair,pair,fix a (by simp),fix b (by simp)]
  exact fix t (List.mem_cons_of_mem _ m)

end KnuthNet.Seven
