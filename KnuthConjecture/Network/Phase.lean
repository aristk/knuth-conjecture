import KnuthConjecture.Network.Matrix

set_option autoImplicit false

/-!
# Equality of signals up to a free phase

All claims concern the specified domain. In particular a phase may
be chosen anew after a restriction. Differences of two evaluations
give a criterion that does not require the domain to be inhabited.
-/

namespace KnuthNet

open KnuthMatrix

abbrev Sig := Bits → Bool
abbrev Domain := Bits → Prop
abbrev Values := Bits → Bits

def wire (v : Values) (i : Nat) : Sig := fun x => v x i
def par (v : Values) (r : Row) : Sig := fun x => parityOver r (v x)
def Fixed (D : Domain) (f : Sig) : Prop := ∃ b, ∀ x, D x → f x = b
def Same (D : Domain) (f g : Sig) : Prop := Fixed D (fun x => xor (f x) (g x))
def Holds (D : Domain) (v : Values) (R : Rows) : Prop := ∀ r ∈ R, Fixed D (par v r)

variable {D E : Domain} {f g k l : Sig} {v w : Values} {R S : Rows} {r : Row}

theorem Fixed.of_eq (h : ∀ x, D x → ∀ y, D y → f x = f y) : Fixed D f := by
  by_cases hd : ∃ x, D x
  · obtain ⟨x, hx⟩ := hd
    exact ⟨f x, fun y hy => h y hy x hx⟩
  exact ⟨false, fun x hx => False.elim (hd ⟨x, hx⟩)⟩

#print axioms Fixed.of_eq

theorem Fixed.eq (h : Fixed D f) {x y : Bits} (hx : D x) (hy : D y) :
    f x = f y := by
  obtain ⟨_, hb⟩ := h
  exact (hb x hx).trans (hb y hy).symm

#print axioms Fixed.eq

theorem Fixed.restrict (h : Fixed D f) (he : ∀ x, E x → D x) : Fixed E f := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun x hx => hb x (he x hx)⟩

#print axioms Fixed.restrict

theorem Fixed.const (D : Domain) (b : Bool) : Fixed D (fun _ => b) :=
  ⟨b, fun _ _ => rfl⟩

#print axioms Fixed.const

theorem Fixed.xor (h : Fixed D f) (hg : Fixed D g) :
    Fixed D (fun x => Bool.xor (f x) (g x)) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hg
  exact ⟨Bool.xor a b, fun x hx => by dsimp; rw [ha x hx, hb x hx]⟩

#print axioms Fixed.xor

theorem Fixed.same (h : Fixed D f) (hg : Fixed D g) : Same D f g := h.xor hg

#print axioms Fixed.same

theorem xor_exchange (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  rw [← Bool.xor_assoc, Bool.xor_assoc a b c, Bool.xor_comm b c,
    ← Bool.xor_assoc a c b, Bool.xor_assoc]

#print axioms xor_exchange

theorem Same.of_diff (h : ∀ x, D x → ∀ y, D y → xor (f x) (f y) = xor (g x) (g y)) :
    Same D f g := by
  apply Fixed.of_eq
  intro x hx y hy
  apply bxor_false145
  rw [xor_exchange, h x hx y hy, Bool.xor_self]

#print axioms Same.of_diff

theorem Same.diff (h : Same D f g) {x y : Bits} (hx : D x) (hy : D y) :
    xor (f x) (f y) = xor (g x) (g y) := by
  apply bxor_false145
  rw [xor_exchange, Fixed.eq h hx hy, Bool.xor_self]

#print axioms Same.diff

theorem Same.phase (h : Same D f g) : ∃ b, ∀ x, D x → f x = xor b (g x) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  rw [← hb x hx, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

#print axioms Same.phase

theorem Same.of_phase {b : Bool} (h : ∀ x, D x → f x = xor b (g x)) : Same D f g := by
  refine ⟨b, fun x hx => ?_⟩
  change xor (f x) (g x) = b
  rw [h x hx, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

#print axioms Same.of_phase

theorem Same.of_eq (h : ∀ x, D x → f x = g x) : Same D f g := by
  exact Same.of_phase (b := false) fun x hx => by rw [h x hx, Bool.false_xor]

#print axioms Same.of_eq

theorem Same.refl (D : Domain) (f : Sig) : Same D f f := Same.of_eq (fun _ _ => rfl)

#print axioms Same.refl

theorem Same.symm (h : Same D f g) : Same D g f :=
  Same.of_diff fun _ hx _ hy => (h.diff hx hy).symm

#print axioms Same.symm

theorem Same.trans (h : Same D f g) (hg : Same D g k) : Same D f k :=
  Same.of_diff fun _ hx _ hy => (h.diff hx hy).trans (hg.diff hx hy)

#print axioms Same.trans

theorem Same.restrict (h : Same D f g) (he : ∀ x, E x → D x) : Same E f g :=
  Fixed.restrict h he

#print axioms Same.restrict

theorem Same.fixed (h : Same D f g) (hg : Fixed D g) : Fixed D f := by
  apply Fixed.of_eq
  intro x hx y hy
  apply bxor_false145
  rw [h.diff hx hy, hg.eq hx hy, Bool.xor_self]

#print axioms Same.fixed

theorem Same.xor (h : Same D f g) (hk : Same D k l) :
    Same D (fun x => Bool.xor (f x) (k x)) (fun x => Bool.xor (g x) (l x)) := by
  apply Same.of_diff
  intro x hx y hy
  rw [xor_exchange, h.diff hx hy, hk.diff hx hy, xor_exchange]

#print axioms Same.xor

theorem Same.parity (h : ∀ i ∈ r, Same D (wire v i) (wire w i)) :
    Same D (par v r) (par w r) := by
  induction r with
  | nil => exact Same.refl _ (fun _ => false)
  | cons i r ih =>
    exact (h i List.mem_cons_self).xor (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

#print axioms Same.parity

theorem Fixed.parity (h : ∀ i ∈ r, Fixed D (wire v i)) : Fixed D (par v r) := by
  induction r with
  | nil => exact Fixed.const _ false
  | cons i r ih =>
    exact (h i List.mem_cons_self).xor (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

#print axioms Fixed.parity

theorem Holds.restrict (h : Holds D v R) (he : ∀ x, E x → D x) : Holds E v R :=
  fun i hi => (h i hi).restrict he

#print axioms Holds.restrict

theorem Holds.subset (h : Holds D v R) (hs : ∀ r ∈ S, r ∈ R) : Holds D v S :=
  fun i hi => h i (hs i hi)

#print axioms Holds.subset

theorem Holds.diff (h : Holds D v R) {x y : Bits} (hx : D x) (hy : D y)
    (hr : r ∈ R) : parityOver r (xorDir (v x) (v y)) = false := by
  unfold xorDir
  rw [parityOver_xor, show parityOver r (v x) = parityOver r (v y) from
    (h r hr).eq hx hy, Bool.xor_self]

#print axioms Holds.diff

theorem Holds.of_diff (h : ∀ x, D x → ∀ y, D y → ∀ r ∈ R,
    parityOver r (xorDir (v x) (v y)) = false) : Holds D v R := by
  intro a ha
  apply Fixed.of_eq
  intro x hx y hy
  have he := h x hx y hy a ha
  unfold xorDir at he
  rw [parityOver_xor] at he
  exact bxor_false145 he

#print axioms Holds.of_diff

theorem Holds.congr (h : Holds D v R) (he : ∀ i ∈ R.flatten, Same D (wire w i) (wire v i)) :
    Holds D w R := fun a ha => (Same.parity (fun i hi =>
      he i (List.mem_flatten.mpr ⟨a, ha, hi⟩))).fixed (h a ha)

#print axioms Holds.congr

end KnuthNet
