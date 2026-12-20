import KnuthConjecture.LowerBound.Flow

set_option autoImplicit false
namespace X11

private theorem Peel.addAtom {σ : State145} {b : Bool} {E L T : List Pin} {n : Nat} {z : S}
    (h : Peel σ b E n) (hz : Atom σ z) (hl : Group σ L z false)
    (hp : T.Perm (L ++ E)) : Peel σ b T (n+1) := by
  induction h generalizing T with
  | base hr => exact .base (.atom hr hz hl hp)
  | @gate E G _ _ x y _ _ hs hg hx hy hb p hne ih =>
    have q : (x :: y :: (L ++ E)).Perm (L ++ x :: y :: E) :=
      ((List.perm_middle.symm).cons x).trans List.perm_middle.symm
    exact .gate (ih q) hs hg hx hy hb
      (hp.trans ((p.append_left L).trans (List.perm_append_comm_assoc L G E))) hne

theorem Flow.peel {σ : State145} {b : Bool} {E : List Pin} {n : Nat}
    (h : Flow σ b E n) : Peel σ b E n := by
  induction h with
  | nil => exact .base .nil
  | atom _ hz hl hp ih => exact ih.addAtom hz hl hp
  | gate _ hs hg hx hy hb hp hne ih => exact .gate ih hs hg hx hy hb hp hne

private theorem liftLabels {α β : Type} {f : α → β} {U V : List β} (p : U.Perm V)
    {A : List α} (ha : A.map f = U) : ∃ B : List α, B.Perm A ∧ B.map f = V := by
  induction p generalizing A with
  | nil => exact ⟨A, .rfl, ha⟩
  | cons x _ ih =>
    obtain ⟨a, R, rfl, rfl, hr⟩ := List.map_eq_cons_iff.mp ha
    obtain ⟨B, hp, hb⟩ := ih hr
    exact ⟨a :: B, hp.cons a, by rw [List.map_cons, hb]⟩
  | swap x y L =>
    obtain ⟨a, R, rfl, rfl, hr⟩ := List.map_eq_cons_iff.mp ha
    obtain ⟨b, B, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hr
    exact ⟨b :: a :: B, .swap .., rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨B, hp, hb⟩ := ih₁ ha
    obtain ⟨C, hq, hc⟩ := ih₂ hb
    exact ⟨C, hq.trans hp, hc⟩

private def request (u : Pin) : S × Nat := (u.val, u.paths)

private theorem splitRequests {W : List (S × Nat)} {T L E : List S}
    (hw : (W.map Prod.fst).Sublist T) (hp : T.Perm (L ++ E)) :
    ∃ A B : List (S × Nat), W.Perm (A ++ B) ∧
      (A.map Prod.fst).Sublist L ∧ (B.map Prod.fst).Sublist E := by
  obtain ⟨U, p, s⟩ := List.exists_perm_sublist hw hp
  obtain ⟨V, q, hv⟩ := liftLabels p.symm rfl
  obtain ⟨I, J, hu, hi, hj⟩ := List.sublist_append_iff.mp s
  obtain ⟨A, B, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp (hv.trans hu)
  exact ⟨A, B, q.symm, hi, hj⟩

private theorem tagGroup {σ : State145} {z : S} {L : List S} {A : List (S × Nat)}
    (b : Bool) (hl : ∀ u ∈ L, Same σ u z) (ha : (A.map Prod.fst).Sublist L) :
    ∃ P, P.map request = A ∧ Group σ P z b := by
  let tag := fun w : S × Nat => Pin.mk w.1 (A.length == 1) b w.2
  refine ⟨A.map tag, ?_, ?_⟩
  · rw [List.map_map]
    exact List.map_id _
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact ⟨hl w.1 (ha.subset (List.mem_map_of_mem hw)), by simp [tag], rfl⟩

private def Tagged (σ : State145) (W : List (S × Nat)) (n : Nat) : Prop :=
  ∃ (P : List Pin) (m : Nat), m ≤ n ∧ P.map request = W ∧ Flow σ false P m

private theorem Tagged.permute {σ : State145} {W V : List (S × Nat)} {n : Nat}
    (p : W.Perm V) (h : Tagged σ V n) : Tagged σ W n := by
  obtain ⟨P, m, hm, hv, hf⟩ := h
  obtain ⟨Q, hq, hw⟩ := liftLabels p.symm hv
  refine ⟨Q, m, hm, hw, ?_⟩
  cases hf with
  | nil => rw [hq.eq_nil]; exact .nil
  | atom h hz hl hp => exact .atom h hz hl (hq.trans hp)
  | gate h hs hg hx hy hb hp hne => exact .gate h hs hg hx hy hb (hq.trans hp) hne

private theorem Net.tag {σ : State145} {T : List S} {n : Nat} (h : Net σ T n)
    {W : List (S × Nat)} (hw : (W.map Prod.fst).Sublist T) : Tagged σ W n := by
  induction h generalizing W with
  | nil =>
    have he : W = [] := by simpa using hw
    exact ⟨[], 0, Nat.le_refl _, he.symm, .nil⟩
  | atom _ hz hl hp ih =>
    obtain ⟨A, B, p, ha, hb⟩ := splitRequests hw hp
    apply Tagged.permute p
    obtain ⟨P, hP, hg⟩ := tagGroup false hl ha
    obtain ⟨R, m, hm, hR, hf⟩ := ih hb
    exact ⟨P ++ R, m+1, Nat.succ_le_succ hm, by rw [List.map_append, hP, hR],
      .atom hf hz hg .rfl⟩
  | @gate E L T n x y z _ hs hl hp ih =>
    obtain ⟨A, B, p, ha, hb⟩ := splitRequests hw hp
    apply Tagged.permute p
    obtain ⟨P, hP, hg⟩ := tagGroup true hl ha
    subst A
    by_cases hne : P = []
    · subst P
      obtain ⟨R, m, hm, hR, hf⟩ := ih (W := B) ((hb.cons y).cons x)
      exact ⟨R, m, Nat.le.step hm, hR, hf⟩
    · obtain ⟨Q, m, hm, hQ, hf⟩ :=
        ih (W := (x, total P) :: (y, total P) :: B) ((hb.cons_cons y).cons_cons x)
      obtain ⟨u, Q', rfl, hu, hQ'⟩ := List.map_eq_cons_iff.mp hQ
      obtain ⟨v, R, rfl, hv, hR⟩ := List.map_eq_cons_iff.mp hQ'
      obtain ⟨rfl, hu'⟩ := Prod.mk.inj hu
      obtain ⟨rfl, hv'⟩ := Prod.mk.inj hv
      exact ⟨P ++ R, m+1, Nat.succ_le_succ hm, by rw [List.map_append, hR],
        .gate hf hs hg hu' hv' (by simp) .rfl hne⟩

theorem Net.annotate {σ : State145} {x : S} {E : List S} {n : Nat}
    (h : Net σ (x :: E) n) :
    ∃ (u : Pin) (R : List Pin) (m : Nat), m ≤ n ∧ u.val = x ∧ vals R = E ∧ u.paths = 1 ∧
      (∀ t ∈ R, t.paths = 0) ∧ Peel σ false (u :: R) m := by
  obtain ⟨P, m, hm, hp, hf⟩ := h.tag (W := (x, 1) :: E.map (fun y => (y, 0)))
    (by simp [Function.comp_def])
  obtain ⟨u, R, rfl, hu, hr⟩ := List.map_eq_cons_iff.mp hp
  obtain ⟨hx, h1⟩ := Prod.mk.inj hu
  refine ⟨u, R, m, hm, hx, ?_, h1, ?_, hf.peel⟩
  · simpa [vals, Function.comp_def, request] using congrArg (List.map Prod.fst) hr
  · intro t ht
    have ht' : request t ∈ R.map request := List.mem_map_of_mem ht
    rw [hr] at ht'
    obtain ⟨_, _, he⟩ := List.mem_map.mp ht'
    exact (Prod.mk.inj he.symm).2

end X11
