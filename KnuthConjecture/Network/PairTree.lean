import KnuthConjecture.Network.OddFour

set_option autoImplicit false

/-! # The shape of a private binary gate on a parity section

A gate separating 00 from 11 has to single out one of these two
corners. After joining two coordinates, the remaining coordinates
are still interchangeable.
-/

namespace KnuthNet.Restriction

variable {α : Type} {L R : List (α → Bool)} {f a b c : α → Bool} {d : Nat}

theorem Binary.diagonal {q : Bool → Bool → Bool} (h : Binary q)
    (ne : q false false ≠ q true true) : q = corner false false ∨ q = corner true true := by
  rcases h with rfl | ⟨p,r,rfl⟩
  · exact (ne rfl).elim
  have eq : p = r := by
    apply Classical.byContradiction
    intro hn
    rw [Bool.eq_not_of_ne hn] at ne
    simp [corner] at ne
  subst r
  cases p
  · exact .inl rfl
  exact .inr rfl

theorem three_ne {x y z : Bool} (h : x ≠ y) (k : x ≠ z) (l : y ≠ z) : False :=
  (three_values id x y z).elim h (fun t => t.elim k l)

theorem Exchangeable.after_pair (h : Exchangeable f (a :: b :: L))
    (q : Bool → Bool → Bool) (hp : L.Perm R) :
    ∃ t : α → α, pull t R = L ∧ pair q a b ∘ t = pair q a b ∧ f ∘ t = f := by
  obtain ⟨t,eq,ans⟩ := h _ ((hp.cons b).cons a)
  obtain ⟨ha,e⟩ := List.cons.inj eq
  obtain ⟨hb,he⟩ := List.cons.inj e
  change a ∘ t = a at ha
  change b ∘ t = b at hb
  exact ⟨_,he,by change pair q (a ∘ t) (b ∘ t) = _; rw [ha,hb],ans⟩

theorem join_control
    (sym : ∀ T, (b :: c :: R).Perm T → ∃ t : α → α,
      pull t T = b :: c :: R ∧ a ∘ t = a ∧ f ∘ t = f)
    (one : Join f a b (c :: R) d) (two : Join f b c (a :: R) d) :
    ∀ x y T, (a :: b :: c :: R).Perm (x :: y :: T) → Join f x y T d := by
  have front (x T) (hp : (b :: c :: R).Perm (x :: T)) : Join f a x T d := by
    obtain ⟨t,eq,e,ans⟩ := sym _ hp
    have he : x ∘ t = b ∧ pull t T = c :: R := List.cons.inj eq
    apply Join.sample t
    rw [ans,e,he.1,he.2]
    exact one
  intro x y T h
  rcases first_or_rest h with ⟨rfl,hp⟩ | ⟨rfl,hp⟩ | ⟨V,hp,ht⟩
  · exact front _ _ hp
  · exact (front _ _ hp).swap
  obtain ⟨t,eq,e,ans⟩ := sym _ hp
  have he : x ∘ t = b ∧ y ∘ t = c ∧ pull t V = R := by
    obtain ⟨h,h'⟩ := List.cons.inj eq
    exact ⟨h,List.cons.inj h'⟩
  apply Join.perm _ ht.symm
  apply Join.sample t
  change Join _ _ _ (a ∘ t :: pull t V) _
  rw [ans,e,he.1,he.2.1,he.2.2]
  exact two

theorem essential_control
    (sym : ∀ T, (b :: R).Perm T → ∃ t : α → α,
      pull t T = b :: R ∧ a ∘ t = a ∧ f ∘ t = f)
    (one : Rows f a b R) : Essential f (a :: b :: R) := by
  intro x T h
  have ha := h.mem_iff.mp List.mem_cons_self
  rcases List.mem_cons.mp ha with rfl | ha
  · have eq := h.cons_inv
    exact fun det => one.essential (fun i j he => det _ _ (fun _ hm => he _ (eq.mem_iff.mpr hm)))
  classical
  have ht := List.perm_cons_erase ha
  have p := ((h.trans (ht.cons x)).trans (.swap _ _ _)).cons_inv
  obtain ⟨t,eq,e,ans⟩ := sym _ p
  have he : x ∘ t = b ∧ pull t (T.erase a) = R := List.cons.inj eq
  have r : Rows f a x (T.erase a) := by
    apply Rows.sample t
    rw [ans,e,he.1,he.2]
    exact one
  exact fun det => r.swap.essential (fun i j hu => det _ _ (fun _ hm => hu _ (ht.mem_iff.mp hm)))

end KnuthNet.Restriction
