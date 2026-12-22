import KnuthConjecture.Network.PathPrice

set_option autoImplicit false

/-! # Three changes for dual corners -/

namespace KnuthNet.Restriction.Edit

open KnuthMatrix

variable {E : Cost} {a b d t : Signal} {p c : Bool} {u v w : Bool → Bool}

/-- A unary function of a sum of two literals cannot be a corner. -/
theorem sum_not_corner (u v w : Bool → Bool)
    (eq : ∀ i j, w (xor (u i) (v j)) = (i && j)) : False := by
  have ne : xor (u false) (v false) ≠ xor (u false) (v true) := by
    intro e
    have q : v false = v true := by simpa using congrArg (xor (u false)) e
    have f := eq true false
    rw [q,eq] at f
    contradiction
  have same := rigid ne ((eq false false).trans (eq false true).symm)
  have e := same (xor (u true) (v true))
  rw [eq,eq] at e
  contradiction

theorem swap_corner (eq : ∀ i j, w (u i && v j) = (i || j)) :
    u ≠ id ∧ v ≠ id ∧ w ≠ id := by
  have x : u false = true := by
    cases e : u false
    · have p := eq false false
      have q := eq false true
      simp only [e,Bool.false_and] at p q
      exact (Bool.false_ne_true (p.symm.trans q)).elim
    rfl
  have y : v false = true := by
    cases e : v false
    · have p := eq false false
      have q := eq true false
      simp only [e,Bool.and_false] at p q
      exact (Bool.false_ne_true (p.symm.trans q)).elim
    rfl
  have z := eq false false
  rw [x,y] at z
  exact ⟨fun h => by rw [h] at x;contradiction,fun h => by rw [h] at y;contradiction,
    fun h => by rw [h] at z;contradiction⟩

theorem swap_or (eq : ∀ i j, w (u i || v j) = (i && j)) :
    u ≠ id ∧ v ≠ id ∧ w ≠ id := by
  have h := swap_corner (u := adjust true u) (v := adjust true v) (w := adjust true w)
    (by intro i j;simp [adjust,eq])
  have e : adjust true id = id := funext fun _ => by simp [adjust]
  exact ⟨fun k => h.1 (k.symm ▸ e),fun k => h.2.1 (k.symm ▸ e),
    fun k => h.2.2 (k.symm ▸ e)⟩

theorem cannot_spend {A B C : TB} (ha : May E A u) (hb : May E B v)
    (hc : May E C w) (len : E.length ≤ 2) (e : u ≠ id ∧ v ≠ id ∧ w ≠ id)
    (ab : ¬EqualCuts A B) (ac : ¬EqualCuts A C) (bc : ¬EqualCuts B C) : False :=
  (ha.resolve_left e.1).at_most_two (hb.resolve_left e.2.1)
    (hc.resolve_left e.2.2) len ab ac bc

theorem xy : ¬EqualCuts X Y :=
  fun h => Bool.false_ne_true ((h (false,false,false) (false,true,false)).mp rfl)

theorem no_conjunction (g : ForkOr E true t b d) (sh : Shape c t b d) (len : E.length ≤ 2) :
    False := by
  obtain ⟨r,w,_,hw,ans⟩ := g.fixed sh len
  obtain ⟨u,v,hu,hv,op⟩ := g.first_high sh
  have eq (i j) : w (cross c (u i) (v j)) = (i && j) := by
    have e := ans i j false
    have h := ans i j true
    rw [(From.planar g.first g.left).2 i j true,op] at h
    simp [goal,invert,disj,X,Y,Z] at e h
    simpa [e] using h.symm
  rw [sh.first] at hw
  cases c
  · exact sum_not_corner _ _ _ eq
  apply cannot_spend hu hv hw len (swap_or eq) xy
  · exact fun h => Bool.false_ne_true ((h (false,false,false) (false,true,false)).mp rfl)
  exact fun h => Bool.false_ne_true ((h (false,false,false) (true,false,false)).mp rfl)

end KnuthNet.Restriction.Edit
