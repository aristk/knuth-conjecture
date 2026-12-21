import KnuthConjecture.Network.TwoAdjustments

set_option autoImplicit false

/-! # Evaluating the same gates after replacing a single signal -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure GateSetting where
  left : Bool
  right : Bool
  out : Bool

abbrev Settings := Box → GateSetting

def Box.evalAt (g : Box) (P : Settings) (x y : Bool) : Bool :=
  xor (P g).out (if g.conj then (xor (P g).left x && xor (P g).right y) else xor x y)

def Follows (D : Domain) (v : Values) (P : Settings) (G : Program) : Prop :=
  ∀ g ∈ G, ∀ x, D x → v x g.dst = g.evalAt P (v x g.a) (v x g.b)

variable {P' : Settings}

theorem Sound.settings (h : Sound D v G) : ∃ P', Follows D v P' G := by
  classical
  have one (g : Box) : ∃ p : GateSetting, g ∈ G → ∀ x, D x →
      v x g.dst = g.evalAt (fun _ => p) (v x g.a) (v x g.b) := by
    by_cases hg : g ∈ G
    · have hp := h _ hg
      unfold Box.ok Op at hp
      split at hp
      · rename_i he
        obtain ⟨l,r,ht⟩ := hp
        obtain ⟨d,hd⟩ := ht.phase
        exact ⟨⟨l,r,d⟩,fun _ x hx => by simpa [Box.evalAt,he,wire] using hd _ hx⟩
      rename_i he
      obtain ⟨d,hd⟩ := hp.phase
      exact ⟨⟨false,false,d⟩,fun _ x hx => by simpa [Box.evalAt,he,wire] using hd _ hx⟩
    exact ⟨⟨false,false,false⟩,fun a => (hg a).elim⟩
  exact ⟨fun g => (one g).choose,fun g => (one g).choose_spec⟩

theorem Follows.sound (h : Follows D v P' G) : Sound D v G := by
  intro g hg
  unfold Box.ok Op
  split
  · rename_i he
    exact ⟨(P' g).left,(P' g).right,Same.of_phase (b := (P' g).out) fun x hx => by
      simpa [Box.evalAt,he,wire] using h _ hg x hx⟩
  rename_i he
  exact Same.of_phase (b := (P' g).out) fun x hx => by simpa [Box.evalAt,he,wire] using h _ hg x hx

theorem Chain.set_gates (h : Chain X G o) (v : Values) (P' : Settings) (D : Domain) :
    ∃ w, (∀ i ∈ X, wire w i = wire v i) ∧ Follows D w P' G := by
  induction G generalizing X v with
  | nil => exact ⟨v,fun _ _ => rfl,by simp [Follows]⟩
  | cons g G ih =>
    let t x := g.evalAt P' (v x g.a) (v x g.b)
    obtain ⟨w,hold,hw⟩ := ih h.2.2.2 (extend v g.dst t)
    have old (l) (hl : l ∈ X) : wire w l = wire v l := by
      rw [hold _ (List.mem_cons_of_mem _ hl)]
      funext x;simp [wire,extend,show l ≠ g.dst from fun e => h.2.2.1 (e ▸ hl)]
    refine ⟨w,old,fun A ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · intro x _
      change wire w _ x = A.evalAt P' (wire w _ x) (wire w _ x)
      rw [hold _ List.mem_cons_self,old _ h.1,old _ h.2.1]
      simp [wire,extend,t]
    exact hw _ ha

theorem Box.ordered (g : Box) (P' : Settings) (hi : g.reads i) (hj : g.reads j)
    (ne : i ≠ j) : ∃ F : Bool → Bool → Bool,
      ∀ x : Bits, g.evalAt P' (x g.a) (x g.b) = F (x i) (x j) := by
  rcases Box.inputs hi hj ne with ⟨e,d⟩ | ⟨e,d⟩
  · exact ⟨g.evalAt P',fun x => by rw [e,d]⟩
  exact ⟨fun x y => g.evalAt P' y x,fun x => by rw [e,d]⟩

theorem Box.ordered_and (g : Box) (P' : Settings) (hg : g.conj = true)
    (hi : g.reads i) (hj : g.reads j) (ne : i ≠ j) :
    ∃ r s d : Bool, ∀ x : Bits, g.evalAt P' (x g.a) (x g.b) = xor d (xor r (x i) && xor s (x j)) := by
  rcases Box.inputs hi hj ne with ⟨e,d⟩ | ⟨e,d⟩
  · exact ⟨(P' g).left,(P' g).right,(P' g).out,fun x => by simp [Box.evalAt,hg,e,d]⟩
  exact ⟨(P' g).right,(P' g).left,(P' g).out,fun x => by simp [Box.evalAt,hg,e,d,Bool.and_comm]⟩

end KnuthNet
