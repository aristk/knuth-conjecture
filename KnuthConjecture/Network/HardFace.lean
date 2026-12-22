import KnuthConjecture.Network.PermuteReads

set_option autoImplicit false

/-! # Transporting a bound along a substitution -/

namespace KnuthNet.Restriction

variable {α β γ : Type} {L R : List (α → Bool)} {f a b : α → Bool} {d : Nat}

theorem Determines.pull (h : Determines f L) (t : β → α) :
    Determines (f ∘ t) (pull t L) := by
  intro x y he
  exact h _ _ (fun _ hm => he _ (List.mem_map_of_mem hm))

theorem Lower.of_pull (t : β → α) (h : Lower (f ∘ t) (pull t L) d) : Lower f L d :=
  Lower.sample t h .rfl ⟨false,fun _ => (Bool.false_xor _).symm⟩

theorem Rows.sample (t : β → α)
    (h : Rows (f ∘ t) (a ∘ t) (b ∘ t) (pull t R)) : Rows f a b R :=
  fun q det => h q (det.pull t)

theorem Join.sample (t : β → α)
    (h : Join (f ∘ t) (a ∘ t) (b ∘ t) (pull t R) d) : Join f a b R d :=
  fun q hq det => Lower.of_pull t (h q hq (det.pull t))

theorem Hard.sample (t : β → α)
    (h : Hard γ (f ∘ t) (a ∘ t) (pull t R) d) : Hard γ f a R d := by
  obtain ⟨u,fix,low⟩ := h
  refine ⟨t ∘ u,fix,?_⟩
  simpa only [pull,List.map_map,Function.comp_def] using low

theorem Join.perm (h : Join f a b R d) (hp : R.Perm L) : Join f a b L d := by
  intro q hq det
  have pm := hp.cons (pair q a b)
  refine (h q hq ?_).perm pm
  exact fun x y he => det x y (fun _ hm => he _ (pm.mem_iff.mpr hm))

theorem Join.swap (h : Join f a b R d) : Join f b a R d := by
  intro q hq det
  let r := fun x y => q y x
  have bin : Binary r := by
    rcases hq with rfl | ⟨p,q,rfl⟩
    · exact .inl (funext fun _ => funext fun _ => Bool.xor_comm _ _)
    exact .inr ⟨q,p,funext fun _ => funext fun _ => Bool.and_comm _ _⟩
  exact h r bin det

theorem Exchangeable.hard (h : Exchangeable f (a :: R)) (p : Hard β f a R d) :
    ∀ x T, (a :: R).Perm (x :: T) → Hard β f x T d := by
  intro x T hp
  obtain ⟨t,eq,ans⟩ := h _ hp
  obtain ⟨he,hT⟩ := List.cons.inj eq
  apply Hard.sample t
  change x ∘ t = a at he
  change pull t T = R at hT
  rw [ans,he,hT]
  exact p

theorem Exchangeable.rows (h : Exchangeable f (a :: b :: R)) (p : Rows f a b R) :
    ∀ x y T, (a :: b :: R).Perm (x :: y :: T) → Rows f x y T := by
  intro x y T hp
  obtain ⟨t,eq,ans⟩ := h _ hp
  have he : x ∘ t = a ∧ y ∘ t = b ∧ pull t T = R := by
    obtain ⟨e,et⟩ := List.cons.inj eq
    exact ⟨e,List.cons.inj et⟩
  apply Rows.sample t
  rw [ans,he.1,he.2.1,he.2.2]
  exact p

theorem Exchangeable.join (h : Exchangeable f (a :: b :: R)) (p : Join f a b R d) :
    ∀ x y T, (a :: b :: R).Perm (x :: y :: T) → Join f x y T d := by
  intro x y T hp
  obtain ⟨t,eq,ans⟩ := h _ hp
  have he : x ∘ t = a ∧ y ∘ t = b ∧ pull t T = R := by
    obtain ⟨e,et⟩ := List.cons.inj eq
    exact ⟨e,List.cons.inj et⟩
  apply Join.sample t
  rw [ans,he.1,he.2.1,he.2.2]
  exact p

theorem Exchangeable.miss (h : Exchangeable f (a :: R)) (p : Lower f R d) :
    Missing f (a :: R) d := by
  intro x T hp _
  obtain ⟨t,eq,ans⟩ := h _ hp
  have e : pull t T = R := (List.cons.inj eq).2
  apply Lower.of_pull t
  rw [e,ans]
  exact p

end KnuthNet.Restriction
