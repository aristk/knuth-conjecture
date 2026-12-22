import KnuthConjecture.Network.FirstPair

set_option autoImplicit false

/-! # Three independent inputs

Fixing a pair gives a unary function of the last variable. Three
distinct such functions rule out a private pair. In particular a
selector needs three gates. Changing the first two variables of a
majority to their XOR and one of them gives exactly this selector.
-/

namespace KnuthChart

def major (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

theorem major.swap (x y z : Bool) : major x y z = major y x z := by
  simp [major, Bool.and_comm, Bool.or_comm, Bool.or_left_comm]

theorem major.last (x y z : Bool) : major x y z = major x z y := by
  simp [major, Bool.and_comm, Bool.or_comm, Bool.or_left_comm]

end KnuthChart

namespace KnuthNet.Restriction

open KnuthChart

abbrev Trio := Bool × Bool × Bool

def X (t : Trio) := t.1
def Y (t : Trio) := t.2.1
def Z (t : Trio) := t.2.2
def trio := [X, Y, Z]

def apply3 (F : Bool → Bool → Bool → Bool) (x : Trio) := F (X x) (Y x) (Z x)

variable {α : Type} {a b c f : α → Bool} {F : Bool → Bool → Bool → Bool}

def rowAt (F : Bool → Bool → Bool → Bool) (p : Bool × Bool) :=
  F p.1 p.2

def DistinctRows (F : Bool → Bool → Bool → Bool) : Prop :=
  ∃ i j k, rowAt F i ≠ rowAt F j ∧ rowAt F i ≠ rowAt F k ∧ rowAt F j ≠ rowAt F k

theorem three_values {ι : Type} (q : ι → Bool) (i j k : ι) :
    q i = q j ∨ q i = q k ∨ q j = q k := by
  by_cases h : q i = q j
  · exact .inl h
  by_cases g : q i = q k
  · exact .inr (.inl g)
  exact .inr (.inr ((Bool.eq_not_of_ne (Ne.symm h)).trans
    (Bool.eq_not_of_ne (Ne.symm g)).symm))

theorem DistinctRows.rows (d : DistinctRows F) (e : Bool → Bool → Bool → α)
    (read : ∀ x y z, a (e x y z) = x ∧ b (e x y z) = y ∧
      c (e x y z) = z ∧ f (e x y z) = F x y z) : Rows f a b [c] := by
  intro p h
  let q := fun i : Bool × Bool => p i.1 i.2
  have eq (i j : Bool × Bool) (he : q i = q j) : rowAt F i = rowAt F j := by
    funext z
    obtain ⟨ai, bi, ci, fi⟩ := read i.1 i.2 z
    obtain ⟨aj, bj, cj, fj⟩ := read j.1 j.2 z
    apply fi.symm.trans
    refine (h _ _ ?_).trans fj
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simpa only [pair, ai, bi, aj, bj, q] using he
    obtain rfl := List.mem_singleton.mp hw
    exact ci.trans cj.symm
  obtain ⟨i, j, k, ij, ik, jk⟩ := d
  rcases three_values q i j k with h | h | h
  · exact ij (eq i j h)
  · exact ik (eq i k h)
  exact jk (eq j k h)

theorem perm_two {ι : Type} {x y u : ι} {R : List ι} (h : [x,y].Perm (u :: R)) :
    u = x ∧ R = [y] ∨ u = y ∧ R = [x] := by
  have hh := h.mem_iff.mpr List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · exact .inl ⟨rfl, List.perm_singleton.mp h.cons_inv.symm⟩
  exact .inr ⟨rfl, List.perm_singleton.mp ((List.Perm.swap _ _ []).trans h).cons_inv.symm⟩

theorem perm_three {ι : Type} {x y z a b : ι} {R : List ι}
    (h : [x,y,z].Perm (a :: b :: R)) (P : ι → ι → List ι → Prop)
    (xy : P x y [z]) (yx : P y x [z]) (xz : P x z [y]) (zx : P z x [y])
    (yz : P y z [x]) (zy : P z y [x]) : P a b R := by
  have hh := h.mem_iff.mpr List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · rcases perm_two h.cons_inv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact xy
    exact xz
  · rcases perm_two ((List.Perm.swap _ _ _).trans h).cons_inv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact yx
    exact yz
  have hp := (List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).trans h)
  rcases perm_two hp.cons_inv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact zx
  exact zy

theorem three_rows (xy : DistinctRows F)
    (xz : DistinctRows (fun x z y => F x y z)) (yz : DistinctRows (fun y z x => F x y z)) :
    Lower (apply3 F) trio 3 := by
  apply by_rows (L := trio) (by decide)
  intro a b R hp
  have h : Rows (apply3 F) X Y [Z] := xy.rows (fun x y z => (x,y,z)) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl⟩)
  have k : Rows (apply3 F) X Z [Y] := xz.rows (fun x z y => (x,y,z)) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl⟩)
  have l : Rows (apply3 F) Y Z [X] := yz.rows (fun y z x => (x,y,z)) (fun _ _ _ => ⟨rfl,rfl,rfl,rfl⟩)
  exact perm_three hp (Rows (apply3 F)) h h.swap k k.swap l l.swap

theorem ne_at {u v : Bool → Bool} (x : Bool) (h : u x ≠ v x) : u ≠ v :=
  fun eq => h (congrFun eq x)

def select (t x z : Bool) := if t then z else x

theorem selector : Lower (apply3 select) trio 3 := by
  apply three_rows
  · -- At (t,x) = 00, 01, 10 the functions of z are 0, 1, z.
    exact ⟨(false,false), (false,true), (true,false),
      ne_at false Bool.false_ne_true, ne_at true Bool.false_ne_true, ne_at false (Ne.symm Bool.false_ne_true)⟩
  · -- At (t,z) = 00, 10, 11 they are x, 0, 1.
    exact ⟨(false,false), (true,false), (true,true),
      ne_at true (Ne.symm Bool.false_ne_true), ne_at false Bool.false_ne_true, ne_at false Bool.false_ne_true⟩
  -- At (x,z) = 00, 11, 01 they are 0, 1, t.
  exact ⟨(false,false), (true,true), (false,true),
    ne_at false Bool.false_ne_true, ne_at true Bool.false_ne_true, ne_at false (Ne.symm Bool.false_ne_true)⟩

/-- The order of the three primaries can be chosen at the first gate. -/
theorem symmetric_three (h : ∀ x y z, F x y z = F y x z)
    (k : ∀ x y z, F x y z = F x z y) {a b : Trio → Bool} {R : List (Trio → Bool)}
    (hp : trio.Perm (a :: b :: R)) :
    ∃ (c : Trio → Bool) (t : Trio → Trio), R = [c] ∧ a ∘ t = X ∧ b ∘ t = Y ∧
      c ∘ t = Z ∧ (apply3 F) ∘ t = apply3 F := by
  refine perm_three hp (fun a b R => ∃ (c : Trio → Bool) (t : Trio → Trio),
    R = [c] ∧ a ∘ t = X ∧ b ∘ t = Y ∧ c ∘ t = Z ∧ (apply3 F) ∘ t = apply3 F)
    ⟨Z, id, rfl, rfl, rfl, rfl, rfl⟩
    ⟨Z, fun t => (Y t,X t,Z t), rfl, rfl, rfl, rfl, funext (fun _ => h _ _ _)⟩
    ⟨Y, fun t => (X t,Z t,Y t), rfl, rfl, rfl, rfl, funext (fun _ => k _ _ _)⟩
    ⟨Y, fun t => (Y t,Z t,X t), rfl, rfl, rfl, rfl, ?_⟩
    ⟨X, fun t => (Z t,X t,Y t), rfl, rfl, rfl, rfl, ?_⟩
    ⟨X, fun t => (Z t,Y t,X t), rfl, rfl, rfl, rfl, ?_⟩
  · exact funext fun _ => (k _ _ _).trans (h _ _ _)
  · exact funext fun _ => (h _ _ _).trans (k _ _ _)
  exact funext fun _ => (h _ _ _).trans ((k _ _ _).trans (h _ _ _))

theorem major_select (t x z : Bool) : major (xor t x) x z = select t x z := by
  cases t <;> cases x <;> simp [major, select]

theorem majority : Lower (apply3 major) trio 4 := by
  apply by_change (L := trio) (by decide)
  · intro a b R hp
    obtain ⟨c, t, rfl, _, hb, hc, hf⟩ := symmetric_three major.swap major.last hp
    intro w
    refine ⟨t (false,w,!w), t (true,w,!w), congrFun hb _, congrFun hb _, ?_, ?_⟩
    · intro l hl
      obtain rfl := List.mem_singleton.mp hl
      exact (congrFun hc (false,w,!w)).trans (congrFun hc (true,w,!w)).symm
    change (apply3 major ∘ t) _ ≠ (apply3 major ∘ t) _
    rw [hf]
    cases w <;> exact Bool.false_ne_true
  intro a b R hp
  obtain ⟨c, t, rfl, ha, hb, hc, hf⟩ := symmetric_three major.swap major.last hp
  let u := fun x : Trio => (xor (X x) (Y x), Y x, Z x)
  apply Lower.sample (t ∘ u) selector
  · have eq : pair xor a b ∘ t = pair xor X Y := by
      change pair xor (a ∘ t) (b ∘ t) = _
      rw [ha, hb]
    have cancel : pair xor X Y ∘ u = X := by
      funext x
      simp [Function.comp, pair, X, Y, u]
    change trio.Perm [(pair xor a b ∘ t) ∘ u, (b ∘ t) ∘ u, (c ∘ t) ∘ u]
    rw [eq, hb, hc, cancel]
    exact .rfl
  refine ⟨false, fun x => ?_⟩
  change (apply3 major ∘ t) (u x) = _
  rw [hf, Bool.false_xor]
  exact major_select _ _ _

#print axioms selector
#print axioms majority

def agree3 (x y z : Bool) := (x == y) && (y == z)

theorem agree3.swap (x y z : Bool) : agree3 x y z = agree3 y x z := by
  by_cases h : x = y
  · rw [h]
  apply Bool.eq_iff_iff.mpr
  simp [agree3, h, Ne.symm h]

theorem agree3.last (x y z : Bool) : agree3 x y z = agree3 x z y := by
  by_cases h : y = z
  · rw [h]
  apply Bool.eq_iff_iff.mpr
  simp [agree3, h, Ne.symm h]

theorem equal_three : Lower (apply3 agree3) trio 3 := by
  have eq : DistinctRows agree3 := by
    -- At 00, 01, 11 we see the functions !z, 0, z.
    exact ⟨(false,false), (false,true), (true,true),
      ne_at false (Ne.symm Bool.false_ne_true), ne_at false (Ne.symm Bool.false_ne_true),
      ne_at true Bool.false_ne_true⟩
  apply three_rows eq
  · rw [show (fun x z y => agree3 x y z) = agree3 from
      funext fun _ => funext fun _ => funext fun _ => agree3.last _ _ _]
    exact eq
  have turn : (fun y z x => agree3 x y z) = agree3 := by
    funext y z x
    exact (agree3.swap _ _ _).trans (agree3.last _ _ _)
  rw [turn]
  exact eq

end KnuthNet.Restriction
