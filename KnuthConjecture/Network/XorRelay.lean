import KnuthConjecture.Network.CoreDifference

set_option autoImplicit false

/-! # Pure XOR transmissions preserve every unmarked port -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

variable {D : Domain} {G H : Program} {U V : List Nat} {o c : Nat} {v u : Values} {x y : Bits} {T : Box}

variable {A B : Box}

variable {f : Wiring} {M : List Nat}

theorem Chain.live_rewrite (h : Chain U G o) (hl : Live G o) (ha : Action f G)
    (hb : ∀ a ∈ G, blocked f a = false) (ho : f o = some c) :
    Live (rewrite f G) c := by
  induction G generalizing U with
  | nil => simp [Live,rewrite]
  | cons a G ih =>
    have ht (b) (e : b ∈ G) := hb b (List.mem_cons_of_mem _ e)
    have hh := ih h.2.2.2 (hl.tail h) ha.tail ht
    have later (i) (hi : i ∈ refs (rewrite f G) c) : i ∈ refs (rewrite f (a :: G)) c := by
      rw [rewrite,List.filterMap_cons]
      cases a.image f
      · exact hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)
    intro b he
    rw [rewrite,List.filterMap_cons] at he
    cases ea : a.image f with
    | none => rw [ea] at he;exact later _ (hh _ he)
    | some t =>
      rw [ea] at he
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨e₁,e₂,e₃,_⟩ := Box.of_image ea
        have hd := ha.head
        simp only [Box.step,e₁,e₂] at hd
        rw [← e₃]
        exact later _ (h.2.2.2.keep (hl.tail h) ha.tail ht ho (hl.first h)
          List.mem_cons_self hd)
      exact later _ (hh _ he)

theorem Box.ok.pass (hs : g.ok D v)
    (a : Same D (wire v g.a) (signal v (f g.a))) (b : Same D (wire v g.b) (signal v (f g.b)))
    (ha : f g.a = none → f g.b = none → False)
    (hc : f g.a = none ∨ f g.b = none → g.conj = false) :
    ∃ z, Same D (wire v g.dst) (wire v z) ∧
      (∀ t : Wiring, t g.a = f g.a → t g.b = f g.b → t g.dst = some z → g.step t) := by
  have he := Op.congr hs a.symm b.symm (Same.refl _ _)
  cases ea : f g.a <;> cases eb : f g.b
  · exact (ha ea eb).elim
  · rename_i z
    rw [ea,eb,hc (.inl ea)] at he
    exact ⟨z,Same.trans he (Same.of_eq (by intro x _;simp [signal])),
      fun t ht hu hz => by simp [Box.step,ht,hu,hz]⟩
  · rename_i z
    rw [ea,eb,hc (.inr eb)] at he
    exact ⟨z,Same.trans he (Same.of_eq (by intro x _;simp [signal])),
      fun t ht hu hz => by simp [Box.step,ht,hu,hz]⟩
  exact ⟨g.dst,Same.refl _ _,fun t ht hu hz => by simp [Box.step,ht,hu,hz]⟩

theorem Chain.pure_xor (h : Chain U G o) (hs : Sound D v G) (hp : Apart M G)
    (hx : ∀ a ∈ G, a.a ∈ M ∨ a.b ∈ M → a.conj = false)
    (hf : Faithful D v f U) (hm : ∀ i ∈ U, f i = none ↔ i ∈ M) (hu : M ⊆ U) :
    ∃ t : Wiring, (∀ i ∈ U, t i = f i) ∧ Faithful D v t (U ++ ids G) ∧
      Action t G ∧ (∀ i ∈ ids G, t i ≠ none) := by
  induction G generalizing U f with
  | nil => exact ⟨f,fun _ _ => rfl,by simpa [ids] using hf,by simp [Action],by simp [ids]⟩
  | cons g G ih =>
    obtain ⟨z,hz,he⟩ := hs.head.pass (hf _ h.1) (hf _ h.2.1)
      (fun a b => hp _ List.mem_cons_self ((hm _ h.1).mp a) ((hm _ h.2.1).mp b))
      (fun e => hx _ List.mem_cons_self (e.imp (hm _ h.1).mp (hm _ h.2.1).mp))
    let k : Wiring := fun i => if i = g.dst then some z else f i
    have old (i : Nat) (hi : i ∈ U) : k i = f i :=
      ite_eq_right (fun e : i = g.dst => h.2.2.1 (e ▸ hi))
    have kd : k g.dst = some z := ite_eq_left rfl
    have hk : Faithful D v k (g.dst :: U) := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [kd];exact hz
      rw [old i hi]
      exact hf i hi
    have mk (i) (hi : i ∈ g.dst :: U) : k i = none ↔ i ∈ M := by
      rcases List.mem_cons.mp hi with rfl | hi
      · simp [kd,show g.dst ∉ M from fun e => h.2.2.1 (hu e)]
      rw [old i hi,hm _ hi]
    obtain ⟨t,keep,ht,ha,hn⟩ := ih h.2.2.2 hs.tail
      (fun _ e => hp _ (List.mem_cons_of_mem _ e))
      (fun _ e => hx _ (List.mem_cons_of_mem _ e)) hk mk
      (fun _ e => List.mem_cons_of_mem _ (hu e))
    have keep' (i) (hi : i ∈ U) := (keep i (List.mem_cons_of_mem _ hi)).trans (old i hi)
    have td := (keep _ List.mem_cons_self).trans kd
    refine ⟨t,keep',fun i hi => ht i (List.perm_middle.mem_iff.mp hi),?_,?_⟩
    · intro a ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact he t (keep' _ h.1) (keep' _ h.2.1) td
      exact ha _ ha'
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · simp [td]
    exact hn _ hi

end KnuthNet
