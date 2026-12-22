import KnuthConjecture.Network.PairTree

set_option autoImplicit false

/-! # Permuting all data inputs while keeping a distinguished bit fixed -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart

variable {α β : Type} {L R : List (α → Bool)} {a b c f : α → Bool} {d : Nat}

def SymmetricData (f c : α → Bool) (L : List (α → Bool)) : Prop :=
  ∀ T, L.Perm T → ∃ t : α → α, pull t T = L ∧ c ∘ t = c ∧ f ∘ t = f

theorem SymmetricData.of_perm
    (h : ∀ T, L.Perm T → ∃ t : α → α, pull t L = T ∧ c ∘ t = c ∧ f ∘ t = f) :
    SymmetricData f c L := by
  intro T hp
  obtain ⟨V,hv,lab⟩ := permute_read hp hp.length_eq.symm
  obtain ⟨t,eq,ctrl,ans⟩ := h _ hv
  exact ⟨t,lab (fun a => a ∘ t) eq,ctrl,ans⟩

theorem separate_control {P : (α → Bool) → List (α → Bool) → Prop}
    (ctrl : ∀ T, L.Perm T → P c T)
    (data : ∀ x V T, L.Perm (x :: V) → T.Perm (c :: V) → P x T) :
    ∀ x T, (c :: L).Perm (x :: T) → P x T := by
  intro x T h
  rcases List.mem_cons.mp (h.mem_iff.mp List.mem_cons_self) with rfl|m
  · exact ctrl _ h.cons_inv
  classical
  have pm := List.perm_cons_erase m
  exact data x _ T ((h.trans (pm.cons _ ) |>.trans (.swap _ _ _)).cons_inv) pm

theorem SymmetricData.missing (h : SymmetricData f c (a :: R))
    (essential : ¬Determines f (a :: R)) (low : Lower f (c :: R) d) :
    Missing f (c :: a :: R) d := by
  apply separate_control
  · intro T p det
    exact (essential fun x y he => det x y (fun _ m => he _ (p.mem_iff.mpr m))).elim
  intro x V T p q _
  obtain ⟨t,eq,ctrl,ans⟩ := h _ p
  have e : pull t V = R := (List.cons.inj eq).2
  apply Lower.perm _ q.symm
  apply Lower.of_pull t
  change Lower _ (c ∘ t :: pull t V) _
  rw [ans,e,ctrl]
  exact low

theorem SymmetricData.hard (h : SymmetricData f c (a :: R))
    (one : Hard β f c (a :: R) d) (two : Hard β f a (c :: R) d) :
    ∀ x T, (c :: a :: R).Perm (x :: T) → Hard β f x T d := by
  apply separate_control
  · intro T p
    obtain ⟨t,eq,ctrl,ans⟩ := h _ p
    apply Hard.sample t
    rw [eq,ctrl,ans]
    exact one
  intro x V T p q
  obtain ⟨t,eq,ctrl,ans⟩ := h _ p
  have e : x ∘ t = a ∧ pull t V = R := List.cons.inj eq
  have step : Hard β f x (c :: V) d := by
    apply Hard.sample t
    change Hard _ _ _ (c ∘ t :: pull t V) _
    rw [ctrl,ans,e.1,e.2]
    exact two
  obtain ⟨u,fix,low⟩ := step
  exact ⟨_,fix,low.perm (q.symm.map _)⟩

end KnuthNet.Restriction
