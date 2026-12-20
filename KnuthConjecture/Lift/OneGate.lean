import KnuthConjecture.Lift.Square

set_option autoImplicit false

namespace KnuthConjecture.Lift

/-!
## Replacing one binary gate

The prefix supplies the two arguments and every wire used again in the
suffix. The suffix is evaluated with an independent bit in place of the
marked gate, even when the gate has several readers.
-/

variable {α β : Type} {A : Pool α} {P : Pool β}
variable {F : Signal α} {τ : α → α} {k l : Nat}

/-- A cut before and after the marked gate, with its two phase laws. -/
structure Cut (A : Pool α) (F : Signal α) (τ : α → α) (k l : Nat) where
  wires : Pool α
  u : Signal α
  v : Signal α
  table : Bool → Bool → Bool
  suffix : Signal (α × Bool)
  p : Bool
  q : Bool
  e : Bool
  before : Builds A k wires
  left : Free wires u
  right : Free wires v
  after : Computes (plug wires) l suffix
  run : ∀ x, suffix (x, table (u x) (v x)) = F x
  flipLeft : ∀ x, u (τ x) = xor (u x) p
  flipRight : ∀ x, v (τ x) = xor (v x) q
  flipSuffix : ∀ x a, suffix (τ x, xor a e) = suffix (x, a)

/-- The general exception requires both operands to flip, no change of the
    suffix argument, and a nonaffine gate. -/
def Affine (B : Bool → Bool → Bool) : Prop :=
  ∃ a b c : Bool, ∀ u v, B u v = xor (xor (a && u) (b && v)) c

def Cut.Simple (c : Cut A F τ k l) : Prop :=
  c.e = true ∨ c.p = false ∨ c.q = false ∨ Affine c.table

def select (F : Signal α) (τ : α → α) (w : β → α) (t : Signal β) : Signal β :=
  fun x => if t x then F (τ (w x)) else F (w x)

namespace Cut

variable (c : Cut A F τ k l)

def bit (w : β → α) (t : Signal β) : Signal β := fun x =>
  xor (c.table (xor (c.u (w x)) (t x && c.p)) (xor (c.v (w x)) (t x && c.q))) (t x && c.e)

theorem feed_bit (w : β → α) (t : Signal β) (x : β) :
    c.suffix (w x, c.bit w t x) = select F τ w t x := by
  unfold select bit
  cases t x
  · simpa only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] using c.run (w x)
  simp only [Bool.true_and, ↓reduceIte]
  rw [← c.flipLeft, ← c.flipRight, ← c.flipSuffix, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false, c.run]

#print axioms feed_bit

theorem of_bit {w : β → α} {t : Signal β} {d : Nat} (ha : ∀ s, c.wires s → Free P (s ∘ w))
    (hbit : Computes P d (c.bit w t)) : Computes P (d + l) (select F τ w t) := by
  refine hbit.bind id (fun _ hs => .of_mem hs) ?_
  intro R hp hq
  have h := c.after.feed (fun x => (w x, c.bit w t x))
    (plug_available (hq _ rfl) w (fun s hs => (ha s hs).mono hp))
  exact (show c.suffix ∘ (fun x => (w x, c.bit w t x)) = select F τ w t from
    funext (c.feed_bit w t)) ▸ h

#print axioms of_bit

variable {w : β → α} {t : Signal β}

theorem bit_two (hp : c.p = false ∨ c.q = false) (he : c.e = false)
    (hu : Free P (c.u ∘ w)) (hv : Free P (c.v ∘ w)) (ht : Free P t) :
    Computes P 2 (c.bit w t) := by
  unfold bit
  rcases hp with hp | hq
  · simp only [hp, he, Bool.and_false, Bool.xor_false]
    exact (hv.binary ht (fun v t => xor v (t && c.q))).finish hu (fun v u => c.table u v)
  simp only [hq, he, Bool.and_false, Bool.xor_false]
  exact (hu.binary ht (fun u t => xor u (t && c.p))).finish hv c.table

#print axioms bit_two

theorem bit_three (he : c.e = false)
    (hu : Free P (c.u ∘ w)) (hv : Free P (c.v ∘ w)) (ht : Free P t) :
    Computes P 3 (c.bit w t) := by
  unfold bit
  simp only [he, Bool.and_false, Bool.xor_false]
  refine .step (fun u t => xor u (t && c.p)) hu ht ?_
  exact (hv.keep.binary ht.keep (fun v t => xor v (t && c.q))).finish Free.latest
    (fun v u => c.table u v)

#print axioms bit_three

/-- A constant derivative of the table can be paid for at its output. -/
theorem bit_constant {d : Bool}
    (hd : ∀ u v, c.table (xor u c.p) (xor v c.q) = xor (c.table u v) d)
    (hu : Free P (c.u ∘ w)) (hv : Free P (c.v ∘ w)) (ht : Free P t) :
    Computes P 2 (c.bit w t) := by
  have heq : c.bit w t = fun x =>
      xor (c.table (c.u (w x)) (c.v (w x))) (t x && xor d c.e) := by
    funext x
    unfold bit
    cases t x <;> simp only [Bool.false_and, Bool.true_and, Bool.xor_false, hd, Bool.xor_assoc]
  rw [heq]
  exact (hu.binary hv c.table).finish ht (fun y t => xor y (t && xor d c.e))

#print axioms bit_constant

theorem bit_affine (h : Affine c.table) (hu : Free P (c.u ∘ w))
    (hv : Free P (c.v ∘ w)) (ht : Free P t) : Computes P 2 (c.bit w t) := by
  obtain ⟨a, b, d, h⟩ := h
  refine c.bit_constant (d := xor (a && c.p) (b && c.q)) ?_ hu hv ht
  intro u v
  rw [h, h]
  simp only [Bool.and_xor_distrib_left]
  have swap (x y z : Bool) : xor x (xor y z) = xor y (xor x z) := by
    rw [← Bool.xor_assoc, Bool.xor_comm x y, Bool.xor_assoc]
  simp only [Bool.xor_assoc, Bool.xor_comm, swap]

#print axioms bit_affine

def guard (u v : Bool) : Bool := c.table (xor u c.p) (xor v c.q) == c.table u v

/-- Where the two table values differ, the two suffix evaluations agree.
    Disjointness therefore forces both to reject. -/
theorem guarded_output (he : c.e = true)
    (hd : ∀ x, ¬ (F x = true ∧ F (τ x) = true)) {b : Bool}
    (hb : ∀ u v, c.table (xor u c.p) (xor v c.q) = c.table u v → c.table u v = b)
    (x : α) (a : Bool) :
    (c.suffix (x, xor a b) && c.guard (c.u x) (c.v x)) =
      (if a then F (τ x) else F x) := by
  have ht := c.run (τ x)
  rw [c.flipLeft, c.flipRight] at ht
  have h := c.flipSuffix x (xor (c.table (xor (c.u x) c.p) (xor (c.v x) c.q)) true)
  rw [he, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, ht] at h
  by_cases hu : c.table (xor (c.u x) c.p) (xor (c.v x) c.q) = c.table (c.u x) (c.v x)
  · rw [guard, hu, beq_self_eq_true, Bool.and_true, ← hb _ _ hu]
    rw [hu] at h
    cases a
    · simpa using c.run x
    simpa using h.symm
  have hx : F (τ x) = F x := by
    rw [h, Bool.xor_true, Bool.eq_not_of_ne hu, Bool.not_not, c.run]
  have hx' : F x = false := Bool.eq_false_iff.mpr fun h' => hd x ⟨h', hx.trans h'⟩
  simp [guard, hu, hx, hx']

#print axioms guarded_output

theorem with_guard (he : c.e = true)
    (hd : ∀ x, ¬ (F x = true ∧ F (τ x) = true)) {b : Bool}
    (hb : ∀ u v, c.table (xor u c.p) (xor v c.q) = c.table u v → c.table u v = b)
    (ha : ∀ s, c.wires s → Free P (s ∘ w)) (ht : Free P t) :
    Computes P (2 + l) (select F τ w t) := by
  have hu := c.left.map w ha
  have hv := c.right.map w ha
  rw [show 2 + l = (l + 1) + 1 by omega]
  refine .step c.guard hu hv ?_
  let a := fun x => (w x, xor (t x) b)
  have hc := c.after.feed a (plug_available (ht.phase b).keep w (fun s hs => (ha s hs).keep)
      (D := adjoin P (fun x => c.guard (c.u (w x)) (c.v (w x)))))
  have h := hc.finish Free.latest Bool.and
  rw [show select F τ w t = fun x =>
    ((c.suffix ∘ a) x && c.guard (c.u (w x)) (c.v (w x))) from
      funext (fun x => (c.guarded_output he hd hb (w x) (t x)).symm)]
  exact h

#print axioms with_guard

/-- Transfer a simultaneous input change to a fresh selector with at most
    one extra binary gate. No involution assumption on the change is needed. -/
theorem one_more (hs : c.Simple) (hd : ∀ x, ¬ (F x = true ∧ F (τ x) = true))
    (hw : ∀ s, A s → Free P (s ∘ w)) (ht : Free P t) :
    Computes P (k + 1 + l + 1) (select F τ w t) := by
  rw [show k + 1 + l + 1 = k + (2 + l) by omega]
  refine c.before.bind w hw ?_
  intro R hp ha
  have hu := c.left.map w ha
  have hv := c.right.map w ha
  have ht' := ht.mono hp
  cases he : c.e
  · apply c.of_bit ha
    rcases hs with h | h | h | h
    · simp [he] at h
    · exact c.bit_two (Or.inl h) he hu hv ht'
    · exact c.bit_two (Or.inr h) he hu hv ht'
    exact c.bit_affine h hu hv ht'
  rcases bit_square c.table c.p c.q with h | ⟨b, hb⟩
  · exact c.of_bit ha (c.bit_constant (d := false) (by simpa using h) hu hv ht')
  exact c.with_guard he hd hb ha ht'

#print axioms one_more

include c in
/-- Two extra gates always suffice, including the nonlinear exception. -/
theorem two_more (hd : ∀ x, ¬ (F x = true ∧ F (τ x) = true))
    (hw : ∀ s, A s → Free P (s ∘ w)) (ht : Free P t) :
    Computes P (k + 1 + l + 2) (select F τ w t) := by
  cases he : c.e
  · rw [show k + 1 + l + 2 = k + (3 + l) by omega]
    refine c.before.bind w hw ?_
    intro R hp ha
    exact c.of_bit ha (c.bit_three he (c.left.map w ha) (c.right.map w ha) (ht.mono hp))
  exact (c.one_more (Or.inl he) hd hw ht).increase (by omega)

#print axioms two_more

end Cut

end KnuthConjecture.Lift
