import KnuthConjecture.Network.SampleDegree

set_option autoImplicit false

/-! # ANDs with a fixed operand do not count towards the degree -/

namespace KnuthNet.Degree

open KnuthMatrix KnuthChart KnuthEquality

variable {D : Domain} {s : Sig} {v : Values} {U : List Nat} {G : Program}
    {o i j k : Nat} {g : Box} {F : Sig → Bool}

theorem Blind.unary (h : Blind F v U k) (par : Parity D F)
    (hj : j ∈ U) (t : Fixed D (wire v i) ∨ Same D (wire v i) (wire v j)) :
    Blind F v (i :: U) k := by
  rcases t with fix|same
  · exact h.constant par fix
  apply h.extend
  intro L sub len
  exact par.and_same (h L sub (by omega)) same (h.factor hj sub len)

def Static (D : Domain) (v : Values) (g : Box) : Prop :=
  Fixed D (wire v g.a) ∨ Fixed D (wire v g.b)

theorem Blind.free (h : Blind F v U k) (par : Parity D F)
    (ha : g.a ∈ U) (hb : g.b ∈ U) (ok : g.ok D v) (off : Static D v g) :
    Blind F v (g.dst :: U) k := by
  unfold Box.ok at ok
  rcases off with fa|fb
  · exact h.unary par hb (ok.fixed_left fa)
  exact h.unary par ha (ok.swap.fixed_left fb)

theorem Blind.useful (h : Blind F v U k) (par : Parity D F)
    (ch : Chain U G o) (snd : Sound D v G) (ans : Same D s (wire v o)) (paid : Box → Bool)
    (ok : ∀ g ∈ G, g.conj = true → paid g = false → Static D v g)
    (len : (G.filter paid).length + 1 < k) : F s = false := by
  induction G generalizing k U with
  | nil => exact h.output par ch ans len
  | cons g G ih =>
    have sub := ih (U := g.dst :: U) (k := k - (paid g).toNat)
      (ch := ch.2.2.2) (snd := snd.tail) (ok := fun _ m => ok _ (List.mem_cons_of_mem _ m))
    apply sub
    · by_cases e : g.conj = true ∧ paid g = false
      · exact (h.free par ch.1 ch.2.1 snd.head (ok _ List.mem_cons_self e.1 e.2)).mono
          (Nat.sub_le _ _)
      apply (h.gate par ch.1 ch.2.1 snd.head).mono
      cases hg : g.conj <;> cases hp : paid g <;> simp_all
    cases hp : paid g <;> simp [hp] at len ⊢ <;> omega

#print axioms Blind.useful

end KnuthNet.Degree
