import KnuthConjecture.LowerBound.Supply

set_option autoImplicit false
namespace X11

private theorem sameReflSO (σ : State145) (x : S) : Same σ x x :=
  ⟨false, fun _ _ => (Bool.xor_false _).symm⟩

private theorem splitSO {σ : State145} {E L T U : List S} {z : S}
    (hl : ∀ u ∈ L, Same σ u z) (hp : T.Perm (L ++ E))
    (hu : ∀ u ∈ U, ∃ v ∈ T, Same σ u v) :
    ∃ A B, U.Perm (A ++ B) ∧ (∀ u ∈ A, Same σ u z) ∧
      ∀ u ∈ B, ∃ v ∈ E, Same σ u v := by
  classical
  refine ⟨_, _, (List.filter_append_perm (fun u => decide (Same σ u z)) U).symm,
    fun u h => of_decide_eq_true (List.mem_filter.mp h).2, ?_⟩
  intro u h
  obtain ⟨hu', hn⟩ := List.mem_filter.mp h
  obtain ⟨v, hv, hs⟩ := hu u hu'
  rcases List.mem_append.mp (hp.mem_iff.mp hv) with hv | hv
  · have hne : ¬ Same σ u z := by simpa using hn
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := hl v hv
    exact (hne ⟨xor b a, fun w hw => by rw [ha w hw, hb w hw, Bool.xor_assoc]⟩).elim
  · exact ⟨v, hv, hs⟩

/-- Each node can supply arbitrarily many copies with independent phases. -/
private theorem Net.trimSO {σ : State145} {E T : List S} {n : Nat} (h : Net σ E n)
    (ht : ∀ u ∈ T, ∃ v ∈ E, Same σ u v) : Net σ T n := by
  induction h generalizing T with
  | nil =>
    cases T with
    | nil => exact .nil
    | cons u T =>
      obtain ⟨_, hv, _⟩ := ht u (by simp)
      exact (List.not_mem_nil hv).elim
  | atom _ ha hl hp ih =>
    obtain ⟨A, B, hAB, hA, hB⟩ := splitSO hl hp ht
    exact .atom (ih hB) ha hA hAB
  | @gate E L U n x y z _ hs hl hp ih =>
    obtain ⟨A, B, hAB, hA, hB⟩ := splitSO hl hp ht
    refine .gate (ih (T := x :: y :: B) ?_) hs hA hAB
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu
    · exact ⟨_, .head _, sameReflSO _ _⟩
    · exact ⟨_, .tail _ (.head _), sameReflSO _ _⟩
    obtain ⟨v, hv, he⟩ := hB u hu
    exact ⟨v, .tail _ (.tail _ hv), he⟩

theorem Supply.trim {σ : State145} {E : List S} {n : Nat} (h : Supply σ E n)
    (hf : ∀ x ∈ E, ¬ Fixed σ x) : ∃ m ≤ n, Net σ E m := by
  obtain ⟨m, hm, L, hL, he⟩ := h
  exact ⟨m, hm, hL.trimSO fun x hx => ⟨x, (he x hx).resolve_left (hf x hx), sameReflSO _ _⟩⟩

open Classical in

noncomputable def activeSO (σ : State145) (E : List S) : List S :=
  E.filter fun x => decide (¬ Fixed σ x)

theorem memActiveSO {σ : State145} {E : List S} {x : S} :
    x ∈ activeSO σ E ↔ x ∈ E ∧ ¬ Fixed σ x := by
  simp [activeSO]

theorem Supply.copy {σ : State145} {E T : List S} {n : Nat} (h : Supply σ E n)
    (he : ∀ x ∈ T, Fixed σ x ∨ ∃ y ∈ E, Same σ x y) : Supply σ T n := by
  obtain ⟨m, hm, L, hL, hmem⟩ := h
  refine ⟨m, hm, activeSO σ T, hL.trimSO ?_, ?_⟩
  · intro x hx
    obtain ⟨ht, hn⟩ := memActiveSO.mp hx
    obtain ⟨y, hy, hs⟩ := (he x ht).resolve_left hn
    rcases hmem y hy with ⟨a, ha⟩ | hy
    · obtain ⟨b, hb⟩ := hs
      exact (hn ⟨xor a b, fun v hv => by rw [hb v hv, ha v hv]⟩).elim
    · exact ⟨y, hy, hs⟩
  · intro x hx
    by_cases hf : Fixed σ x
    · exact .inl hf
    · exact .inr (memActiveSO.mpr ⟨hx, hf⟩)

theorem Supply.add {σ : State145} {E : List S} {n : Nat} {x y z : S} (h : Supply σ E n)
    (hx : x ∈ E) (hy : y ∈ E) (hs : Sum σ x y z) : Supply σ (z :: E) (n+1) := by
  have alias {u : S} (hu : u ∈ E) (hz : Same σ z u) : Supply σ (z :: E) (n+1) := by
    obtain ⟨m, hm, hw⟩ := h
    have h' : Supply σ E (n+1) := ⟨m, by omega, hw⟩
    apply h'.copy
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .inr ⟨u, hu, hz⟩
    · exact .inr ⟨v, hv, sameReflSO _ _⟩
  obtain ⟨m, hm, L, hL, he⟩ := h
  rcases he x hx with ⟨a, ha⟩ | hx'
  · obtain ⟨b, hb⟩ := hs
    exact alias hy ⟨xor a b, fun v hv => by
      simp only [hb v hv, ha v hv]
      rw [Bool.xor_comm a, Bool.xor_assoc]⟩
  rcases he y hy with ⟨a, ha⟩ | hy'
  · obtain ⟨b, hb⟩ := hs
    exact alias hx ⟨xor a b, fun v hv => by simp only [hb v hv, ha v hv, Bool.xor_assoc]⟩
  have inputs : Net σ (x :: y :: L) m := by
    apply hL.trimSO
    intro u hu
    refine ⟨u, ?_, sameReflSO _ _⟩
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | hu <;> assumption
  refine ⟨m+1, by omega, z :: L, .gate (L := [z]) inputs hs ?_ (.refl _), ?_⟩
  · intro u hu
    rw [List.mem_singleton.mp hu]
    exact sameReflSO _ _
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .inr (.head _)
    · exact (he u hu).imp_right (.tail _)

theorem fixedSubSO {σ τ : State145} (hs : Sub σ τ) {x : S}
    (h : Fixed σ x) : Fixed τ x := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun v hv => hb v (hs.dom v hv)⟩

theorem Supply.sub {σ τ : State145} {E : List S} {n : Nat} (h : Supply σ E n)
    (hs : Sub σ τ) : Supply τ E n := by
  have keep {x y : S} (hxy : Same σ x y) : Same τ x y := by
    obtain ⟨b, hb⟩ := hxy
    exact ⟨b, fun v hv => hb v (hs.dom v hv)⟩
  obtain ⟨m, hm, L, hL, he⟩ := h
  refine ⟨m, hm, L, ?_, fun x hx => (he x hx).imp_left (fixedSubSO hs)⟩
  clear he hm
  induction hL with
  | nil => exact .nil
  | atom _ ha hl hp ih => exact .atom ih (hs.atoms _ ha) (fun u hu => keep (hl u hu)) hp
  | gate _ hg hl hp ih => exact .gate ih (keep hg) (fun u hu => keep (hl u hu)) hp

theorem massActiveSO {σ τ : State145} (hs : Sub σ τ) (E : List S) :
    (activeSO σ E).length = mass σ E ∧ mass τ (activeSO σ E) = mass τ E := by
  induction E with
  | nil => simp [activeSO, mass]
  | cons x E ih =>
    by_cases hx : Fixed σ x
    · simp [activeSO, mass, wt, hx, fixedSubSO hs hx] at ih ⊢
      exact ih
    · simp [activeSO, mass, wt, hx, Nat.add_comm] at ih ⊢
      exact ih

theorem One.apply {N : Nat} (oh : One N) {σ : State145} {x : S} {E : List S} {n : Nat}
    (hi : Inst11 σ) (hle : n ≤ N) (h : Supply σ (x :: E) n) :
    ∃ τ, Sub σ τ ∧ Fixed τ x ∧ ∃ m ≤ n, Supply τ E m ∧
      phi11 σ - phi11 τ + m + mass τ E ≤ (n : Int) + mass σ E + 3 := by
  by_cases hx : Fixed σ x
  · refine ⟨σ, ⟨hi, fun _ hv => hv, fun _ _ => rfl, fun _ ha => ha, .inl rfl⟩,
      hx, n, Nat.le_refl _, ?_, by omega⟩
    exact h.copy fun u hu => .inr ⟨u, .tail _ hu, sameReflSO _ _⟩
  have ha : Supply σ (x :: activeSO σ E) n := by
    apply h.copy
    intro u hu
    refine .inr ⟨u, ?_, sameReflSO _ _⟩
    exact List.mem_cons.mpr ((List.mem_cons.mp hu).imp_right fun he => (memActiveSO.mp he).1)
  obtain ⟨k, hk, hn⟩ := ha.trim (by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hx
    · exact (memActiveSO.mp hu).2)
  obtain ⟨τ, hs, hf, m, hm, ht, hc⟩ := oh hi (Nat.le_trans hk hle) hn
  obtain ⟨hl, he⟩ := massActiveSO hs E
  rw [hl, he] at hc
  refine ⟨τ, hs, hf x (.head _), m, Nat.le_trans hm hk, ht.copy ?_, by omega⟩
  intro u hu
  by_cases hfix : Fixed σ u
  · exact .inl (fixedSubSO hs hfix)
  · exact .inr ⟨u, memActiveSO.mpr ⟨hu, hfix⟩, sameReflSO _ _⟩

end X11
