import KnuthConjecture.Small.L4SmallSpectrum30Triangle

set_option autoImplicit false

/-- Canonical ANF on variables 0 and 1. -/
def ss30Poly01 (A p q e : Bool) (x : Nat → Bool) : Bool :=
  xor (xor (xor A (p && x 0)) (q && x 1)) (e && x 0 && x 1)

/-- Canonical ANF on variables 0 and 2. -/
def ss30Poly02 (A p q e : Bool) (x : Nat → Bool) : Bool :=
  xor (xor (xor A (p && x 0)) (q && x 2)) (e && x 0 && x 2)

/-- Canonical ANF on variables 1 and 2. -/
def ss30Poly12 (A p q e : Bool) (x : Nat → Bool) : Bool :=
  xor (xor (xor A (p && x 1)) (q && x 2)) (e && x 1 && x 2)

/-- Canonical affine function of variable 0. -/
def ss30Poly0 (A p : Bool) (x : Nat → Bool) : Bool := xor A (p && x 0)

/-- Canonical affine function of variable 1. -/
def ss30Poly1 (A p : Bool) (x : Nat → Bool) : Bool := xor A (p && x 1)

/-- Canonical affine function of variable 2. -/
def ss30Poly2 (A p : Bool) (x : Nat → Bool) : Bool := xor A (p && x 2)

/-- Exact opposite-edge and cubic coefficients when the two two-variable
    factors share variable 0. -/
theorem ss30_overlap_shared0_coeffs
    (A p q e B r s f : Bool) :
    pairCoeff12
        (fun x => ss30Poly01 A p q e x && ss30Poly02 B r s f x) =
        (q && s) ∧
      cubicCoeff012
        (fun x => ss30Poly01 A p q e x && ss30Poly02 B r s f x) =
        xor (xor (q && f) (e && s)) (e && f) := by
  cases A <;> cases p <;> cases q <;> cases e <;>
    cases B <;> cases r <;> cases s <;> cases f <;>
    exact ⟨rfl, rfl⟩

/-- Exact opposite-edge and cubic coefficients when the two two-variable
    factors share variable 1. -/
theorem ss30_overlap_shared1_coeffs
    (A p q e B r s f : Bool) :
    pairCoeff02
        (fun x => ss30Poly01 A p q e x && ss30Poly12 B r s f x) =
        (p && s) ∧
      cubicCoeff012
        (fun x => ss30Poly01 A p q e x && ss30Poly12 B r s f x) =
        xor (xor (p && f) (e && s)) (e && f) := by
  cases A <;> cases p <;> cases q <;> cases e <;>
    cases B <;> cases r <;> cases s <;> cases f <;>
    exact ⟨rfl, rfl⟩

/-- Exact opposite-edge and cubic coefficients when the two two-variable
    factors share variable 2. -/
theorem ss30_overlap_shared2_coeffs
    (A p q e B r s f : Bool) :
    pairCoeff01
        (fun x => ss30Poly02 A p q e x && ss30Poly12 B r s f x) =
        (p && r) ∧
      cubicCoeff012
        (fun x => ss30Poly02 A p q e x && ss30Poly12 B r s f x) =
        xor (xor (p && f) (e && r)) (e && f) := by
  cases A <;> cases p <;> cases q <;> cases e <;>
    cases B <;> cases r <;> cases s <;> cases f <;>
    exact ⟨rfl, rfl⟩

/-- In the shared-0 normal form, a present opposite edge plus at least one
    genuine quadratic factor forces the cubic coefficient.  This contains
    both verified special cases: XOR×AND and AND×AND. -/
theorem ss30_overlap_shared0_forces_cubic
    (A p q e B r s f : Bool)
    (hedge : e || f = true)
    (h12 : pairCoeff12
        (fun x => ss30Poly01 A p q e x && ss30Poly02 B r s f x) = true) :
    cubicCoeff012
        (fun x => ss30Poly01 A p q e x && ss30Poly02 B r s f x) = true := by
  have h := ss30_overlap_shared0_coeffs A p q e B r s f
  rw [h.1] at h12
  rw [h.2]
  cases e <;> cases f <;> cases q <;> cases s <;> simp_all

/-- Shared-variable-1 version of `ss30_overlap_shared0_forces_cubic`. -/
theorem ss30_overlap_shared1_forces_cubic
    (A p q e B r s f : Bool)
    (hedge : e || f = true)
    (h02 : pairCoeff02
        (fun x => ss30Poly01 A p q e x && ss30Poly12 B r s f x) = true) :
    cubicCoeff012
        (fun x => ss30Poly01 A p q e x && ss30Poly12 B r s f x) = true := by
  have h := ss30_overlap_shared1_coeffs A p q e B r s f
  rw [h.1] at h02
  rw [h.2]
  cases e <;> cases f <;> cases p <;> cases s <;> simp_all

/-- Shared-variable-2 version of `ss30_overlap_shared0_forces_cubic`. -/
theorem ss30_overlap_shared2_forces_cubic
    (A p q e B r s f : Bool)
    (hedge : e || f = true)
    (h01 : pairCoeff01
        (fun x => ss30Poly02 A p q e x && ss30Poly12 B r s f x) = true) :
    cubicCoeff012
        (fun x => ss30Poly02 A p q e x && ss30Poly12 B r s f x) = true := by
  have h := ss30_overlap_shared2_coeffs A p q e B r s f
  rw [h.1] at h01
  rw [h.2]
  cases e <;> cases f <;> cases p <;> cases r <;> simp_all

/-- Two factors supported on the same pair {0,1} cannot create an x0*x2 edge. -/
theorem ss30_same01_missing02
    (A p q e B r s f : Bool) :
    pairCoeff02
      (fun x => ss30Poly01 A p q e x && ss30Poly01 B r s f x) = false := by
  cases A <;> cases p <;> cases q <;> cases e <;>
  cases B <;> cases r <;> cases s <;> cases f <;> rfl

/-- Two factors supported on the same pair {0,2} cannot create an x0*x1 edge. -/
theorem ss30_same02_missing01
    (A p q e B r s f : Bool) :
    pairCoeff01
      (fun x => ss30Poly02 A p q e x && ss30Poly02 B r s f x) = false := by
  cases A <;> cases p <;> cases q <;> cases e <;>
  cases B <;> cases r <;> cases s <;> cases f <;> rfl

/-- Two factors supported on the same pair {1,2} cannot create an x0*x1 edge. -/
theorem ss30_same12_missing01
    (A p q e B r s f : Bool) :
    pairCoeff01
      (fun x => ss30Poly12 A p q e x && ss30Poly12 B r s f x) = false := by
  cases A <;> cases p <;> cases q <;> cases e <;>
  cases B <;> cases r <;> cases s <;> cases f <;> rfl

/-- Fixed Boolean-ring expansion of an `xorLike` gate. -/
theorem ss30_evalGate_xorLike_expand
    (a u v : Bool) :
    evalGate (.xorLike a) u v = xor (xor a u) v := by
  cases a <;> cases u <;> cases v <;> rfl

/-- Inputs used by the coefficient layer have no support above coordinate 2. -/
def SS30Support3 (x : Nat → Bool) : Prop :=
  ∀ i : Nat, 3 ≤ i → x i = false

/-- Pointwise equality on assignments supported inside `{0,1,2}`. -/
def SS30EqOn3
    (f g : (Nat → Bool) → Bool) : Prop :=
  ∀ x : Nat → Bool, SS30Support3 x → f x = g x

private theorem ss30_support3_zero :
    SS30Support3 (fun _ : Nat => false) := by
  intro i hi
  rfl

private theorem ss30_support3_updAt
    {x : Nat → Bool} (hx : SS30Support3 x)
    {i : Nat} (hi : i < 3) (b : Bool) :
    SS30Support3 (updAt x i b) := by
  intro j hj
  have hji : j ≠ i := by omega
  simp [updAt, hji, hx j hj]

/-- `topCoeff` of order at most 3 only probes assignments supported in the
    first three coordinates. -/
theorem ss30_topCoeff_congr_on3 :
    ∀ (n : Nat) (f g : (Nat → Bool) → Bool),
      n ≤ 3 → SS30EqOn3 f g → topCoeff f n = topCoeff g n := by
  intro n
  induction n with
  | zero =>
      intro f g hn hfg
      exact hfg (fun _ => false) ss30_support3_zero
  | succ n ih =>
      intro f g hn hfg
      have hnlt : n < 3 := by omega
      simp only [topCoeff]
      rw [ih
        (fun x => f (updAt x n true))
        (fun x => g (updAt x n true))
        (by omega)]
      · rw [ih
          (fun x => f (updAt x n false))
          (fun x => g (updAt x n false))
          (by omega)]
        intro x hx
        exact hfg (updAt x n false) (ss30_support3_updAt hx hnlt false)
      · intro x hx
        exact hfg (updAt x n true) (ss30_support3_updAt hx hnlt true)

/-- `pairCoeff01` respects equality on three-coordinate-supported inputs. -/
theorem ss30_pairCoeff01_congr_on3
    {f g : (Nat → Bool) → Bool} (hfg : SS30EqOn3 f g) :
    pairCoeff01 f = pairCoeff01 g := by
  exact ss30_topCoeff_congr_on3 2 f g (by omega) hfg

/-- `pairCoeff02` respects equality on three-coordinate-supported inputs. -/
theorem ss30_pairCoeff02_congr_on3
    {f g : (Nat → Bool) → Bool} (hfg : SS30EqOn3 f g) :
    pairCoeff02 f = pairCoeff02 g := by
  unfold pairCoeff02
  apply topCoeff_congr 2
  intro y
  apply hfg
  intro i hi
  have hi0 : i ≠ 0 := by omega
  have hi2 : i ≠ 2 := by omega
  simp [hi0, hi2]

/-- `pairCoeff12` respects equality on three-coordinate-supported inputs. -/
theorem ss30_pairCoeff12_congr_on3
    {f g : (Nat → Bool) → Bool} (hfg : SS30EqOn3 f g) :
    pairCoeff12 f = pairCoeff12 g := by
  unfold pairCoeff12
  apply topCoeff_congr 2
  intro y
  apply hfg
  intro i hi
  have hi1 : i ≠ 1 := by omega
  have hi2 : i ≠ 2 := by omega
  simp [hi1, hi2]

/-- `cubicCoeff012` respects equality on three-coordinate-supported inputs. -/
theorem ss30_cubicCoeff012_congr_on3
    {f g : (Nat → Bool) → Bool} (hfg : SS30EqOn3 f g) :
    cubicCoeff012 f = cubicCoeff012 g := by
  exact ss30_topCoeff_congr_on3 3 f g (by omega) hfg

/-- Generic one-variable affine normal form on one of the first 3 inputs. -/
def ss30PolyAt (i : Fin 3) (A p : Bool) (x : Nat → Bool) : Bool :=
  xor A (p && x i.1)

/-- Generic two-variable degree-at-most-2 normal form. -/
def ss30PolyPair
    (i j : Fin 3) (A p q e : Bool) (x : Nat → Bool) : Bool :=
  xor (xor (xor A (p && x i.1)) (q && x j.1))
    (e && x i.1 && x j.1)

/-- Every unary Boolean function is affine. -/
theorem ss30_unary_bool_affine (phi : Bool → Bool) :
    ∃ A p : Bool, ∀ y : Bool, phi y = xor A (p && y) := by
  refine ⟨phi false, xor (phi false) (phi true), ?_⟩
  intro y
  cases h0 : phi false <;> cases h1 : phi true <;> cases y <;>
    simp [h0, h1]

/-- A three-coordinate raw atom is a constant or one literal. -/
inductive SS30AtomNormal (f : (Nat → Bool) → Bool) : Prop
  | const (b : Bool)
      (h : SS30EqOn3 f (fun _ => b)) : SS30AtomNormal f
  | var (i : Fin 3)
      (h : SS30EqOn3 f (fun x => x i.1)) : SS30AtomNormal f

/-- Generic raw-wire normal form without splitting the three literal indices
    into separate disjuncts. -/
theorem ss30_rawWire_atomNormal
    {w : Wire} (hw : RawWire w) :
    SS30AtomNormal (fun x => getWire x [] w) := by
  cases w with
  | const b =>
      exact SS30AtomNormal.const b (by
        intro x hx
        rfl)
  | gate k =>
      simp [RawWire] at hw
  | inp i =>
      by_cases hi : i < 3
      · exact SS30AtomNormal.var ⟨i, hi⟩ (by
          intro x hx
          rfl)
      · exact SS30AtomNormal.const false (by
          intro x hx
          have hi3 : 3 ≤ i := by omega
          simpa [getWire] using hx i hi3)

/-- Raw-operand XOR gates are affine in at most two of the first three
    coordinates. -/
inductive SS30RawXorNormal (f : (Nat → Bool) → Bool) : Prop
  | one (i : Fin 3) (A p : Bool)
      (h : SS30EqOn3 f (ss30PolyAt i A p)) : SS30RawXorNormal f
  | two (i j : Fin 3) (hij : i ≠ j) (A p q : Bool)
      (h : SS30EqOn3 f (ss30PolyPair i j A p q false)) :
      SS30RawXorNormal f

/-- Raw-operand AND gates are either affine in one coordinate or have one
    genuine two-coordinate quadratic edge. -/
inductive SS30RawAndNormal (f : (Nat → Bool) → Bool) : Prop
  | one (i : Fin 3) (A p : Bool)
      (h : SS30EqOn3 f (ss30PolyAt i A p)) : SS30RawAndNormal f
  | two (i j : Fin 3) (hij : i ≠ j) (A p q : Bool)
      (h : SS30EqOn3 f (ss30PolyPair i j A p q true)) :
      SS30RawAndNormal f

private theorem ss30_evalGate_andLike_poly
    (a b c u v : Bool) :
    evalGate (.andLike a b c) u v =
      xor (xor (xor (xor (a && b) c) (b && u)) (a && v)) (u && v) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

/-- A `xorLike` gate whose two physical operands are raw has the normal form
    recorded by `SS30RawXorNormal`. -/
theorem ss30_raw_xor_gate_normal
    (bias : Bool) {u v : Wire}
    (hu : RawWire u) (hv : RawWire v) :
    SS30RawXorNormal
      (fun x => evalGate (.xorLike bias)
        (getWire x [] u) (getWire x [] v)) := by
  have hU := ss30_rawWire_atomNormal hu
  have hV := ss30_rawWire_atomNormal hv
  cases hU with
  | const bu hbu =>
      cases hV with
      | const bv hbv =>
          exact SS30RawXorNormal.one ⟨0, by omega⟩
            (evalGate (.xorLike bias) bu bv) false (by
              intro x hx
              dsimp only
              simp only [hbu x hx, hbv x hx]
              simp [ss30PolyAt])
      | var j hvj =>
          obtain ⟨A, p, hphi⟩ :=
            ss30_unary_bool_affine (fun y => evalGate (.xorLike bias) bu y)
          exact SS30RawXorNormal.one j A p (by
            intro x hx
            dsimp only
            simp only [hbu x hx, hvj x hx, hphi]
            rfl)
  | var i hui =>
      cases hV with
      | const bv hbv =>
          obtain ⟨A, p, hphi⟩ :=
            ss30_unary_bool_affine (fun y => evalGate (.xorLike bias) y bv)
          exact SS30RawXorNormal.one i A p (by
            intro x hx
            dsimp only
            simp only [hui x hx, hbv x hx, hphi]
            rfl)
      | var j hvj =>
          by_cases hij : i = j
          · subst j
            obtain ⟨A, p, hphi⟩ :=
              ss30_unary_bool_affine (fun y => evalGate (.xorLike bias) y y)
            exact SS30RawXorNormal.one i A p (by
              intro x hx
              dsimp only
              simp only [hui x hx, hvj x hx, hphi]
              rfl)
          · exact SS30RawXorNormal.two i j hij bias true true (by
              intro x hx
              dsimp only
              simp only [hui x hx, hvj x hx]
              simp [ss30PolyPair, ss30_evalGate_xorLike_expand])

/-- An `andLike` gate whose two physical operands are raw has the normal form
    recorded by `SS30RawAndNormal`. -/
theorem ss30_raw_and_gate_normal
    (a b c : Bool) {u v : Wire}
    (hu : RawWire u) (hv : RawWire v) :
    SS30RawAndNormal
      (fun x => evalGate (.andLike a b c)
        (getWire x [] u) (getWire x [] v)) := by
  have hU := ss30_rawWire_atomNormal hu
  have hV := ss30_rawWire_atomNormal hv
  cases hU with
  | const bu hbu =>
      cases hV with
      | const bv hbv =>
          exact SS30RawAndNormal.one ⟨0, by omega⟩
            (evalGate (.andLike a b c) bu bv) false (by
              intro x hx
              dsimp only
              simp only [hbu x hx, hbv x hx]
              simp [ss30PolyAt])
      | var j hvj =>
          obtain ⟨A, p, hphi⟩ :=
            ss30_unary_bool_affine (fun y => evalGate (.andLike a b c) bu y)
          exact SS30RawAndNormal.one j A p (by
            intro x hx
            dsimp only
            simp only [hbu x hx, hvj x hx, hphi]
            rfl)
  | var i hui =>
      cases hV with
      | const bv hbv =>
          obtain ⟨A, p, hphi⟩ :=
            ss30_unary_bool_affine (fun y => evalGate (.andLike a b c) y bv)
          exact SS30RawAndNormal.one i A p (by
            intro x hx
            dsimp only
            simp only [hui x hx, hbv x hx, hphi]
            rfl)
      | var j hvj =>
          by_cases hij : i = j
          · subst j
            obtain ⟨A, p, hphi⟩ :=
              ss30_unary_bool_affine (fun y => evalGate (.andLike a b c) y y)
            exact SS30RawAndNormal.one i A p (by
              intro x hx
              dsimp only
              simp only [hui x hx, hvj x hx, hphi]
              rfl)
          · exact SS30RawAndNormal.two i j hij
              (xor (a && b) c) b a (by
                intro x hx
                dsimp only
                simp only [hui x hx, hvj x hx]
                unfold ss30PolyPair
                rw [ss30_evalGate_andLike_poly]
                simp)

private theorem ss30_xor_three_front
    (A U V W c : Bool) :
    xor (xor (xor (xor A U) V) W) c =
      xor (xor (xor (xor A c) U) V) W := by
  cases A <;> cases U <;> cases V <;> cases W <;> cases c <;> rfl

/-- Toggling a two-variable normal form only toggles its constant term. -/
theorem ss30_polyPair_xor_const
    (i j : Fin 3) (A p q e c : Bool) (x : Nat → Bool) :
    xor (ss30PolyPair i j A p q e x) c =
      ss30PolyPair i j (xor A c) p q e x := by
  unfold ss30PolyPair
  exact ss30_xor_three_front
    A (p && x i.1) (q && x j.1) (e && x i.1 && x j.1) c

private theorem ss30_topCoeff_const_two (c : Bool) :
    topCoeff (fun _ : Nat → Bool => c) 2 = false := by
  cases c <;> rfl

private theorem ss30_topCoeff_const_three (c : Bool) :
    topCoeff (fun _ : Nat → Bool => c) 3 = false := by
  cases c <;> rfl

/-- Adding a constant does not change any of the three quadratic coefficients
    or the cubic coefficient. -/
theorem ss30_coeffs_xor_const
    (f : (Nat → Bool) → Bool) (c : Bool) :
    pairCoeff01 (fun x => xor (f x) c) = pairCoeff01 f ∧
    pairCoeff02 (fun x => xor (f x) c) = pairCoeff02 f ∧
    pairCoeff12 (fun x => xor (f x) c) = pairCoeff12 f ∧
    cubicCoeff012 (fun x => xor (f x) c) = cubicCoeff012 f := by
  constructor
  · unfold pairCoeff01
    rw [topCoeff_xor f (fun _ => c) 2, ss30_topCoeff_const_two]
    simp
  constructor
  · unfold pairCoeff02
    rw [topCoeff_xor
      (fun y => f (fun i => if i = 0 then y 0 else if i = 2 then y 1 else false))
      (fun _ => c) 2,
      ss30_topCoeff_const_two]
    simp
  constructor
  · unfold pairCoeff12
    rw [topCoeff_xor
      (fun y => f (fun i => if i = 1 then y 0 else if i = 2 then y 1 else false))
      (fun _ => c) 2,
      ss30_topCoeff_const_two]
    simp
  · unfold cubicCoeff012
    rw [topCoeff_xor f (fun _ => c) 3, ss30_topCoeff_const_three]
    simp

/-- Coefficient transfer through a biased final AND once the two input biases
    have been absorbed into normal-form constant terms. -/
theorem ss30_finalAnd_coeff_transfer
    (PF PF' PG PG' : (Nat → Bool) → Bool)
    (a b c : Bool)
    (hF : ∀ x, xor (PF x) a = PF' x)
    (hG : ∀ x, xor (PG x) b = PG' x) :
    pairCoeff01 (fun x => evalGate (.andLike a b c) (PF x) (PG x)) =
        pairCoeff01 (fun x => PF' x && PG' x) ∧
    pairCoeff02 (fun x => evalGate (.andLike a b c) (PF x) (PG x)) =
        pairCoeff02 (fun x => PF' x && PG' x) ∧
    pairCoeff12 (fun x => evalGate (.andLike a b c) (PF x) (PG x)) =
        pairCoeff12 (fun x => PF' x && PG' x) ∧
    cubicCoeff012 (fun x => evalGate (.andLike a b c) (PF x) (PG x)) =
        cubicCoeff012 (fun x => PF' x && PG' x) := by
  have hpoint :
      ∀ x,
        evalGate (.andLike a b c) (PF x) (PG x) =
          xor (PF' x && PG' x) c := by
    intro x
    simp only [evalGate]
    rw [hF x, hG x]
  have hc := ss30_coeffs_xor_const (fun x => PF' x && PG' x) c
  constructor
  · calc
      pairCoeff01 (fun x => evalGate (.andLike a b c) (PF x) (PG x)) =
          pairCoeff01 (fun x => xor (PF' x && PG' x) c) :=
        pairCoeff01_congr hpoint
      _ = pairCoeff01 (fun x => PF' x && PG' x) := hc.1
  constructor
  · calc
      pairCoeff02 (fun x => evalGate (.andLike a b c) (PF x) (PG x)) =
          pairCoeff02 (fun x => xor (PF' x && PG' x) c) :=
        pairCoeff02_congr hpoint
      _ = pairCoeff02 (fun x => PF' x && PG' x) := hc.2.1
  constructor
  · calc
      pairCoeff12 (fun x => evalGate (.andLike a b c) (PF x) (PG x)) =
          pairCoeff12 (fun x => xor (PF' x && PG' x) c) :=
        pairCoeff12_congr hpoint
      _ = pairCoeff12 (fun x => PF' x && PG' x) := hc.2.2.1
  · calc
      cubicCoeff012 (fun x => evalGate (.andLike a b c) (PF x) (PG x)) =
          cubicCoeff012 (fun x => xor (PF' x && PG' x) c) :=
        cubicCoeff012_congr hpoint
      _ = cubicCoeff012 (fun x => PF' x && PG' x) := hc.2.2.2

/-- Physical biased-AND version of the shared-0 overlap lemma. -/
theorem ss30_finalAnd_shared0_forces_cubic
    (A p q e B r s f a b c : Bool)
    (hedge : e || f = true)
    (h12 : pairCoeff12
      (fun x => evalGate (.andLike a b c)
        (ss30Poly01 A p q e x) (ss30Poly02 B r s f x)) = true) :
    cubicCoeff012
      (fun x => evalGate (.andLike a b c)
        (ss30Poly01 A p q e x) (ss30Poly02 B r s f x)) = true := by
  have ht := ss30_finalAnd_coeff_transfer
    (ss30Poly01 A p q e) (ss30Poly01 (xor A a) p q e)
    (ss30Poly02 B r s f) (ss30Poly02 (xor B b) r s f)
    a b c
    (fun x => by
      simpa [ss30Poly01, ss30PolyPair] using
        ss30_polyPair_xor_const ⟨0, by omega⟩ ⟨1, by omega⟩ A p q e a x)
    (fun x => by
      simpa [ss30Poly02, ss30PolyPair] using
        ss30_polyPair_xor_const ⟨0, by omega⟩ ⟨2, by omega⟩ B r s f b x)
  have hprod :
      pairCoeff12
        (fun x => ss30Poly01 (xor A a) p q e x &&
          ss30Poly02 (xor B b) r s f x) = true := by
    rw [← ht.2.2.1]
    exact h12
  have hc :=
    ss30_overlap_shared0_forces_cubic
      (xor A a) p q e (xor B b) r s f hedge hprod
  rw [ht.2.2.2]
  exact hc

/-- Physical biased-AND version of the shared-1 overlap lemma. -/
theorem ss30_finalAnd_shared1_forces_cubic
    (A p q e B r s f a b c : Bool)
    (hedge : e || f = true)
    (h02 : pairCoeff02
      (fun x => evalGate (.andLike a b c)
        (ss30Poly01 A p q e x) (ss30Poly12 B r s f x)) = true) :
    cubicCoeff012
      (fun x => evalGate (.andLike a b c)
        (ss30Poly01 A p q e x) (ss30Poly12 B r s f x)) = true := by
  have ht := ss30_finalAnd_coeff_transfer
    (ss30Poly01 A p q e) (ss30Poly01 (xor A a) p q e)
    (ss30Poly12 B r s f) (ss30Poly12 (xor B b) r s f)
    a b c
    (fun x => by
      simpa [ss30Poly01, ss30PolyPair] using
        ss30_polyPair_xor_const ⟨0, by omega⟩ ⟨1, by omega⟩ A p q e a x)
    (fun x => by
      simpa [ss30Poly12, ss30PolyPair] using
        ss30_polyPair_xor_const ⟨1, by omega⟩ ⟨2, by omega⟩ B r s f b x)
  have hprod :
      pairCoeff02
        (fun x => ss30Poly01 (xor A a) p q e x &&
          ss30Poly12 (xor B b) r s f x) = true := by
    rw [← ht.2.1]
    exact h02
  have hc :=
    ss30_overlap_shared1_forces_cubic
      (xor A a) p q e (xor B b) r s f hedge hprod
  rw [ht.2.2.2]
  exact hc

/-- Physical biased-AND version of the shared-2 overlap lemma. -/
theorem ss30_finalAnd_shared2_forces_cubic
    (A p q e B r s f a b c : Bool)
    (hedge : e || f = true)
    (h01 : pairCoeff01
      (fun x => evalGate (.andLike a b c)
        (ss30Poly02 A p q e x) (ss30Poly12 B r s f x)) = true) :
    cubicCoeff012
      (fun x => evalGate (.andLike a b c)
        (ss30Poly02 A p q e x) (ss30Poly12 B r s f x)) = true := by
  have ht := ss30_finalAnd_coeff_transfer
    (ss30Poly02 A p q e) (ss30Poly02 (xor A a) p q e)
    (ss30Poly12 B r s f) (ss30Poly12 (xor B b) r s f)
    a b c
    (fun x => by
      simpa [ss30Poly02, ss30PolyPair] using
        ss30_polyPair_xor_const ⟨0, by omega⟩ ⟨2, by omega⟩ A p q e a x)
    (fun x => by
      simpa [ss30Poly12, ss30PolyPair] using
        ss30_polyPair_xor_const ⟨1, by omega⟩ ⟨2, by omega⟩ B r s f b x)
  have hprod :
      pairCoeff01
        (fun x => ss30Poly02 (xor A a) p q e x &&
          ss30Poly12 (xor B b) r s f x) = true := by
    rw [← ht.1]
    exact h01
  have hc :=
    ss30_overlap_shared2_forces_cubic
      (xor A a) p q e (xor B b) r s f hedge hprod
  rw [ht.2.2.2]
  exact hc
