import KnuthConjecture.Small.L4SmallSpectrum30TriangleRound3

set_option autoImplicit false

/-- Full quadratic triangle implies the cubic coefficient. -/
def SS30TriangleCubic (f : (Nat → Bool) → Bool) : Prop :=
  pairCoeff01 f = true →
  pairCoeff02 f = true →
  pairCoeff12 f = true →
  cubicCoeff012 f = true

private theorem ss30_polyPair_01 (A p q e : Bool) :
    ss30PolyPair ⟨0, by omega⟩ ⟨1, by omega⟩ A p q e =
      ss30Poly01 A p q e := by
  funext x
  simp [ss30PolyPair, ss30Poly01, Bool.and_assoc]

private theorem ss30_polyPair_02 (A p q e : Bool) :
    ss30PolyPair ⟨0, by omega⟩ ⟨2, by omega⟩ A p q e =
      ss30Poly02 A p q e := by
  funext x
  rfl

private theorem ss30_polyPair_10 (A p q e : Bool) :
    ss30PolyPair ⟨1, by omega⟩ ⟨0, by omega⟩ A p q e =
      ss30Poly01 A q p e := by
  funext x
  simp [ss30PolyPair, ss30Poly01, Bool.xor_comm, Bool.xor_left_comm,
    Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

private theorem ss30_polyPair_12 (A p q e : Bool) :
    ss30PolyPair ⟨1, by omega⟩ ⟨2, by omega⟩ A p q e =
      ss30Poly12 A p q e := by
  funext x
  rfl

private theorem ss30_polyPair_20 (A p q e : Bool) :
    ss30PolyPair ⟨2, by omega⟩ ⟨0, by omega⟩ A p q e =
      ss30Poly02 A q p e := by
  funext x
  simp [ss30PolyPair, ss30Poly02, Bool.xor_comm, Bool.xor_left_comm,
    Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

private theorem ss30_polyPair_21 (A p q e : Bool) :
    ss30PolyPair ⟨2, by omega⟩ ⟨1, by omega⟩ A p q e =
      ss30Poly12 A q p e := by
  funext x
  simp [ss30PolyPair, ss30Poly12, Bool.xor_comm, Bool.xor_left_comm,
    Bool.and_comm, Bool.and_left_comm, Bool.and_assoc]

/-- A source normal form supported on at most two of the first three inputs. -/
inductive SS30PairNormal (f : (Nat → Bool) → Bool) : Prop
  | one (i : Fin 3) (A p : Bool)
      (h : SS30EqOn3 f (ss30PolyAt i A p)) : SS30PairNormal f
  | two (i j : Fin 3) (hij : i ≠ j) (A p q e : Bool)
      (h : SS30EqOn3 f (ss30PolyPair i j A p q e)) : SS30PairNormal f

/-- Forget whether a raw one-gate normal came from XOR or AND. -/
theorem ss30_pairNormal_of_rawXorNormal
    {f : (Nat → Bool) → Bool} (h : SS30RawXorNormal f) :
    SS30PairNormal f := by
  cases h with
  | one i A p h => exact SS30PairNormal.one i A p h
  | two i j hij A p q h =>
      exact SS30PairNormal.two i j hij A p q false h

/-- Forget whether a raw one-gate normal came from XOR or AND. -/
theorem ss30_pairNormal_of_rawAndNormal
    {f : (Nat → Bool) → Bool} (h : SS30RawAndNormal f) :
    SS30PairNormal f := by
  cases h with
  | one i A p h => exact SS30PairNormal.one i A p h
  | two i j hij A p q h =>
      exact SS30PairNormal.two i j hij A p q true h

/-- Every `Fin 3` index is 0, 1, or 2. -/
theorem ss30_fin3_cases (i : Fin 3) :
    i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
  have h : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
  rcases h with h0 | h1 | h2
  · left
    apply Fin.ext
    exact h0
  · right; left
    apply Fin.ext
    exact h1
  · right; right
    apply Fin.ext
    exact h2

/-- A function of only x0 and x1 has no x0*x2 coefficient. -/
theorem ss30_fun01_missing02 (phi : Bool → Bool → Bool) :
    pairCoeff02 (fun x => phi (x 0) (x 1)) = false := by
  simp [pairCoeff02, topCoeff, updAt]

/-- A function of only x0 and x2 has no x0*x1 coefficient. -/
theorem ss30_fun02_missing01 (phi : Bool → Bool → Bool) :
    pairCoeff01 (fun x => phi (x 0) (x 2)) = false := by
  simp [pairCoeff01, topCoeff, updAt]

/-- A function of only x1 and x2 has no x0*x1 coefficient. -/
theorem ss30_fun12_missing01 (phi : Bool → Bool → Bool) :
    pairCoeff01 (fun x => phi (x 1) (x 2)) = false := by
  simp [pairCoeff01, topCoeff, updAt]

/-- No function of two distinct coordinates can have all three quadratic
    pair coefficients present. -/
theorem ss30_two_coord_not_full_triangle
    (i j : Fin 3) (hij : i ≠ j) (phi : Bool → Bool → Bool) :
    ¬ (pairCoeff01 (fun x => phi (x i.1) (x j.1)) = true ∧
       pairCoeff02 (fun x => phi (x i.1) (x j.1)) = true ∧
       pairCoeff12 (fun x => phi (x i.1) (x j.1)) = true) := by
  rcases ss30_fin3_cases i with hi | hi | hi <;>
  rcases ss30_fin3_cases j with hj | hj | hj
  all_goals subst i
  all_goals subst j
  all_goals simp at hij
  · intro h
    have hm := ss30_fun01_missing02 phi
    exact Bool.noConfusion (hm.symm.trans h.2.1)
  · intro h
    have hm := ss30_fun02_missing01 phi
    exact Bool.noConfusion (hm.symm.trans h.1)
  · intro h
    have hm := ss30_fun01_missing02 (fun u v => phi v u)
    have hm' : pairCoeff02 (fun x => phi (x 1) (x 0)) = false := by
      simpa using hm
    exact Bool.noConfusion (hm'.symm.trans h.2.1)
  · intro h
    have hm := ss30_fun12_missing01 phi
    exact Bool.noConfusion (hm.symm.trans h.1)
  · intro h
    have hm := ss30_fun02_missing01 (fun u v => phi v u)
    have hm' : pairCoeff01 (fun x => phi (x 2) (x 0)) = false := by
      simpa using hm
    exact Bool.noConfusion (hm'.symm.trans h.1)
  · intro h
    have hm := ss30_fun12_missing01 (fun u v => phi v u)
    have hm' : pairCoeff01 (fun x => phi (x 2) (x 1)) = false := by
      simpa using hm
    exact Bool.noConfusion (hm'.symm.trans h.1)

/-- Every binary Boolean function has a four-coefficient ANF. -/
theorem ss30_binary_bool_poly (phi : Bool → Bool → Bool) :
    ∃ A p q e : Bool, ∀ u v : Bool,
      phi u v =
        xor (xor (xor A (p && u)) (q && v)) (e && u && v) := by
  refine ⟨phi false false,
    xor (phi false false) (phi true false),
    xor (phi false false) (phi false true),
    xor (xor (phi false false) (phi true false))
      (xor (phi false true) (phi true true)), ?_⟩
  intro u v
  cases h00 : phi false false <;>
  cases h10 : phi true false <;>
  cases h01 : phi false true <;>
  cases h11 : phi true true <;>
  cases u <;> cases v <;> simp [h00, h10, h01, h11]

/-- Fixed shared-support calculation: an arbitrary binary post-processing of
    a {0,1}-polynomial and x2 has full triangle only with cubic present. -/
theorem ss30_post01_2_triangle_forces_cubic
    (A p q e : Bool) (phi : Bool → Bool → Bool)
    (h01 : pairCoeff01 (fun x => phi (ss30Poly01 A p q e x) (x 2)) = true)
    (h02 : pairCoeff02 (fun x => phi (ss30Poly01 A p q e x) (x 2)) = true)
    (h12 : pairCoeff12 (fun x => phi (ss30Poly01 A p q e x) (x 2)) = true) :
    cubicCoeff012 (fun x => phi (ss30Poly01 A p q e x) (x 2)) = true := by
  obtain ⟨B, r, s, t, hphi⟩ := ss30_binary_bool_poly phi
  have hpoint : ∀ x : Nat → Bool,
      phi (ss30Poly01 A p q e x) (x 2) =
        xor (xor (xor B (r && ss30Poly01 A p q e x)) (s && x 2))
          (t && ss30Poly01 A p q e x && x 2) := by
    intro x
    exact hphi _ _
  rw [pairCoeff01_congr hpoint] at h01
  rw [pairCoeff02_congr hpoint] at h02
  rw [pairCoeff12_congr hpoint] at h12
  rw [cubicCoeff012_congr hpoint]
  cases A <;> cases p <;> cases q <;> cases e <;>
  cases B <;> cases r <;> cases s <;> cases t <;>
    simp [ss30Poly01, pairCoeff01, pairCoeff02, pairCoeff12,
      cubicCoeff012, topCoeff, updAt] at h01 h02 h12 ⊢

/-- x1 is the missing coordinate from support {0,2}. -/
theorem ss30_post02_1_triangle_forces_cubic
    (A p q e : Bool) (phi : Bool → Bool → Bool)
    (h01 : pairCoeff01 (fun x => phi (ss30Poly02 A p q e x) (x 1)) = true)
    (h02 : pairCoeff02 (fun x => phi (ss30Poly02 A p q e x) (x 1)) = true)
    (h12 : pairCoeff12 (fun x => phi (ss30Poly02 A p q e x) (x 1)) = true) :
    cubicCoeff012 (fun x => phi (ss30Poly02 A p q e x) (x 1)) = true := by
  obtain ⟨B, r, s, t, hphi⟩ := ss30_binary_bool_poly phi
  have hpoint : ∀ x : Nat → Bool,
      phi (ss30Poly02 A p q e x) (x 1) =
        xor (xor (xor B (r && ss30Poly02 A p q e x)) (s && x 1))
          (t && ss30Poly02 A p q e x && x 1) := by
    intro x
    exact hphi _ _
  rw [pairCoeff01_congr hpoint] at h01
  rw [pairCoeff02_congr hpoint] at h02
  rw [pairCoeff12_congr hpoint] at h12
  rw [cubicCoeff012_congr hpoint]
  cases A <;> cases p <;> cases q <;> cases e <;>
  cases B <;> cases r <;> cases s <;> cases t <;>
    simp [ss30Poly02, pairCoeff01, pairCoeff02, pairCoeff12,
      cubicCoeff012, topCoeff, updAt] at h01 h02 h12 ⊢

/-- x0 is the missing coordinate from support {1,2}. -/
theorem ss30_post12_0_triangle_forces_cubic
    (A p q e : Bool) (phi : Bool → Bool → Bool)
    (h01 : pairCoeff01 (fun x => phi (ss30Poly12 A p q e x) (x 0)) = true)
    (h02 : pairCoeff02 (fun x => phi (ss30Poly12 A p q e x) (x 0)) = true)
    (h12 : pairCoeff12 (fun x => phi (ss30Poly12 A p q e x) (x 0)) = true) :
    cubicCoeff012 (fun x => phi (ss30Poly12 A p q e x) (x 0)) = true := by
  obtain ⟨B, r, s, t, hphi⟩ := ss30_binary_bool_poly phi
  have hpoint : ∀ x : Nat → Bool,
      phi (ss30Poly12 A p q e x) (x 0) =
        xor (xor (xor B (r && ss30Poly12 A p q e x)) (s && x 0))
          (t && ss30Poly12 A p q e x && x 0) := by
    intro x
    exact hphi _ _
  rw [pairCoeff01_congr hpoint] at h01
  rw [pairCoeff02_congr hpoint] at h02
  rw [pairCoeff12_congr hpoint] at h12
  rw [cubicCoeff012_congr hpoint]
  cases A <;> cases p <;> cases q <;> cases e <;>
  cases B <;> cases r <;> cases s <;> cases t <;>
    simp [ss30Poly12, pairCoeff01, pairCoeff02, pairCoeff12,
      cubicCoeff012, topCoeff, updAt] at h01 h02 h12 ⊢

/-- Generic pairwise-distinct version of the previous three fixed support
    calculations. -/
theorem ss30_post_pair_missing_triangle_forces_cubic
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (A p q e : Bool) (phi : Bool → Bool → Bool)
    (h01 : pairCoeff01 (fun x => phi (ss30PolyPair i j A p q e x) (x k.1)) = true)
    (h02 : pairCoeff02 (fun x => phi (ss30PolyPair i j A p q e x) (x k.1)) = true)
    (h12 : pairCoeff12 (fun x => phi (ss30PolyPair i j A p q e x) (x k.1)) = true) :
    cubicCoeff012 (fun x => phi (ss30PolyPair i j A p q e x) (x k.1)) = true := by
  rcases ss30_fin3_cases i with hi | hi | hi <;>
  rcases ss30_fin3_cases j with hj | hj | hj <;>
  rcases ss30_fin3_cases k with hk | hk | hk
  all_goals subst i
  all_goals subst j
  all_goals subst k
  all_goals simp at hij hik hjk
  · rw [ss30_polyPair_01 A p q e] at h01 h02 h12 ⊢
    exact ss30_post01_2_triangle_forces_cubic A p q e phi h01 h02 h12
  · rw [ss30_polyPair_02 A p q e] at h01 h02 h12 ⊢
    exact ss30_post02_1_triangle_forces_cubic A p q e phi h01 h02 h12
  · rw [ss30_polyPair_10 A p q e] at h01 h02 h12 ⊢
    exact ss30_post01_2_triangle_forces_cubic A q p e phi h01 h02 h12
  · rw [ss30_polyPair_12 A p q e] at h01 h02 h12 ⊢
    exact ss30_post12_0_triangle_forces_cubic A p q e phi h01 h02 h12
  · rw [ss30_polyPair_20 A p q e] at h01 h02 h12 ⊢
    exact ss30_post02_1_triangle_forces_cubic A q p e phi h01 h02 h12
  · rw [ss30_polyPair_21 A p q e] at h01 h02 h12 ⊢
    exact ss30_post12_0_triangle_forces_cubic A q p e phi h01 h02 h12

/-- A function represented by `SS30PairNormal` cannot already carry a full
    quadratic triangle. -/
theorem ss30_pairNormal_not_full_triangle
    {f : (Nat → Bool) → Bool} (hf : SS30PairNormal f) :
    ¬ (pairCoeff01 f = true ∧ pairCoeff02 f = true ∧ pairCoeff12 f = true) := by
  cases hf with
  | one i A p h =>
      -- A unary form misses every pair coefficient involving either absent
      -- coordinate.  Split only on which of the three coordinates it is.
      rcases ss30_fin3_cases i with hi | hi | hi
      · subst i
        intro htri
        have hm : pairCoeff12 (ss30Poly0 A p) = false := by
          simp [ss30Poly0, pairCoeff12, topCoeff]
        have hc := ss30_pairCoeff12_congr_on3 h
        rw [hc] at htri
        exact Bool.noConfusion (hm.symm.trans htri.2.2)
      · subst i
        intro htri
        have hm : pairCoeff02 (ss30Poly1 A p) = false := by
          simp [ss30Poly1, pairCoeff02, topCoeff]
        have hc := ss30_pairCoeff02_congr_on3 h
        rw [hc] at htri
        exact Bool.noConfusion (hm.symm.trans htri.2.1)
      · subst i
        intro htri
        have hm : pairCoeff01 (ss30Poly2 A p) = false := by
          simp [ss30Poly2, pairCoeff01, topCoeff, updAt]
        have hc := ss30_pairCoeff01_congr_on3 h
        rw [hc] at htri
        exact Bool.noConfusion (hm.symm.trans htri.1)
  | two i j hij A p q e h =>
      intro htri
      have hbad := ss30_two_coord_not_full_triangle i j hij
        (fun u v => xor (xor (xor A (p && u)) (q && v)) (e && u && v))
      apply hbad
      have h01c := ss30_pairCoeff01_congr_on3 h
      have h02c := ss30_pairCoeff02_congr_on3 h
      have h12c := ss30_pairCoeff12_congr_on3 h
      constructor
      · have hc := h01c.symm
        change pairCoeff01 (fun u => xor (xor (xor A (p && u i.1))
          (q && u j.1)) (e && u i.1 && u j.1)) = pairCoeff01 f at hc
        exact hc.trans htri.1
      constructor
      · have hc := h02c.symm
        change pairCoeff02 (fun u => xor (xor (xor A (p && u i.1))
          (q && u j.1)) (e && u i.1 && u j.1)) = pairCoeff02 f at hc
        exact hc.trans htri.2.1
      · have hc := h12c.symm
        change pairCoeff12 (fun u => xor (xor (xor A (p && u i.1))
          (q && u j.1)) (e && u i.1 && u j.1)) = pairCoeff12 f at hc
        exact hc.trans htri.2.2

/-- `SS30EqOn3` is preserved by any fixed binary Boolean post-processing. -/
theorem ss30_eqOn3_binary
    (phi : Bool → Bool → Bool)
    {f f' g g' : (Nat → Bool) → Bool}
    (hf : SS30EqOn3 f f') (hg : SS30EqOn3 g g') :
    SS30EqOn3
      (fun x => phi (f x) (g x))
      (fun x => phi (f' x) (g' x)) := by
  intro x hx
  dsimp only
  rw [hf x hx, hg x hx]

/-- Any binary function of two distinct coordinates has a `SS30PairNormal`. -/
theorem ss30_pairNormal_of_binary_coords
    (i j : Fin 3) (hij : i ≠ j) (phi : Bool → Bool → Bool) :
    SS30PairNormal (fun x => phi (x i.1) (x j.1)) := by
  obtain ⟨A, p, q, e, hphi⟩ := ss30_binary_bool_poly phi
  exact SS30PairNormal.two i j hij A p q e (by
    intro x hx
    dsimp only
    rw [hphi]
    rfl)

/-- Any unary function of one coordinate has a one-coordinate normal form. -/
theorem ss30_pairNormal_of_unary_coord
    (i : Fin 3) (phi : Bool → Bool) :
    SS30PairNormal (fun x => phi (x i.1)) := by
  obtain ⟨A, p, hphi⟩ := ss30_unary_bool_affine phi
  exact SS30PairNormal.one i A p (by
    intro x hx
    dsimp only
    rw [hphi]
    rfl)

/-- Post-processing a two-coordinate normal with one raw atom has the
    triangle=>cubic property.  This is the generic two-gate/dead-middle
    closure used repeatedly below. -/
theorem ss30_pairNormal_post_atom_tc
    {f z : (Nat → Bool) → Bool}
    (hf : SS30PairNormal f)
    (hz : SS30AtomNormal z)
    (phi : Bool → Bool → Bool) :
    SS30TriangleCubic (fun x => phi (f x) (z x)) := by
  intro h01 h02 h12
  cases hf with
  | one i A p hf =>
      cases hz with
      | const bz hz =>
          have heq : SS30EqOn3
              (fun x => phi (f x) (z x))
              (fun x => phi (ss30PolyAt i A p x) bz) :=
            ss30_eqOn3_binary phi hf hz
          have hn : SS30PairNormal
              (fun x => phi (ss30PolyAt i A p x) bz) := by
            have hu := ss30_pairNormal_of_unary_coord i
              (fun y => phi (xor A (p && y)) bz)
            simpa [ss30PolyAt] using hu
          have hbad := ss30_pairNormal_not_full_triangle hn
          apply False.elim
          apply hbad
          constructor
          · rw [← ss30_pairCoeff01_congr_on3 heq]
            exact h01
          constructor
          · rw [← ss30_pairCoeff02_congr_on3 heq]
            exact h02
          · rw [← ss30_pairCoeff12_congr_on3 heq]
            exact h12
      | var k hz =>
          by_cases hik : i = k
          · subst k
            have heq : SS30EqOn3
                (fun x => phi (f x) (z x))
                (fun x => phi (ss30PolyAt i A p x) (x i.1)) :=
              ss30_eqOn3_binary phi hf hz
            have hn : SS30PairNormal
                (fun x => phi (ss30PolyAt i A p x) (x i.1)) := by
              have hu := ss30_pairNormal_of_unary_coord i
                (fun y => phi (xor A (p && y)) y)
              simpa [ss30PolyAt] using hu
            have hbad := ss30_pairNormal_not_full_triangle hn
            apply False.elim
            apply hbad
            constructor
            · rw [← ss30_pairCoeff01_congr_on3 heq]
              exact h01
            constructor
            · rw [← ss30_pairCoeff02_congr_on3 heq]
              exact h02
            · rw [← ss30_pairCoeff12_congr_on3 heq]
              exact h12
          · have heq : SS30EqOn3
                (fun x => phi (f x) (z x))
                (fun x => phi (ss30PolyAt i A p x) (x k.1)) :=
              ss30_eqOn3_binary phi hf hz
            have hn : SS30PairNormal
                (fun x => phi (ss30PolyAt i A p x) (x k.1)) := by
              have hb := ss30_pairNormal_of_binary_coords i k hik
                (fun u v => phi (xor A (p && u)) v)
              simpa [ss30PolyAt] using hb
            have hbad := ss30_pairNormal_not_full_triangle hn
            apply False.elim
            apply hbad
            constructor
            · rw [← ss30_pairCoeff01_congr_on3 heq]
              exact h01
            constructor
            · rw [← ss30_pairCoeff02_congr_on3 heq]
              exact h02
            · rw [← ss30_pairCoeff12_congr_on3 heq]
              exact h12
  | two i j hij A p q e hf =>
      cases hz with
      | const bz hz =>
          have heq : SS30EqOn3
              (fun x => phi (f x) (z x))
              (fun x => phi (ss30PolyPair i j A p q e x) bz) :=
            ss30_eqOn3_binary phi hf hz
          obtain ⟨B, r, s, t, hpoly⟩ :=
            ss30_binary_bool_poly (fun u v => phi
              (xor (xor (xor A (p && u)) (q && v)) (e && u && v)) bz)
          have hn : SS30PairNormal
              (fun x => phi (ss30PolyPair i j A p q e x) bz) :=
            SS30PairNormal.two i j hij B r s t (by
              intro x hx
              simpa [ss30PolyPair] using hpoly (x i.1) (x j.1))
          have hbad := ss30_pairNormal_not_full_triangle hn
          apply False.elim
          apply hbad
          constructor
          · rw [← ss30_pairCoeff01_congr_on3 heq]
            exact h01
          constructor
          · rw [← ss30_pairCoeff02_congr_on3 heq]
            exact h02
          · rw [← ss30_pairCoeff12_congr_on3 heq]
            exact h12
      | var k hz =>
          by_cases hik : i = k
          · subst k
            have heq : SS30EqOn3
                (fun x => phi (f x) (z x))
                (fun x => phi (ss30PolyPair i j A p q e x) (x i.1)) :=
              ss30_eqOn3_binary phi hf hz
            obtain ⟨B, r, s, t, hpoly⟩ :=
              ss30_binary_bool_poly (fun u v => phi
                (xor (xor (xor A (p && u)) (q && v)) (e && u && v)) u)
            have hn : SS30PairNormal
                (fun x => phi (ss30PolyPair i j A p q e x) (x i.1)) :=
              SS30PairNormal.two i j hij B r s t (by
                intro x hx
                simpa [ss30PolyPair] using hpoly (x i.1) (x j.1))
            have hbad := ss30_pairNormal_not_full_triangle hn
            apply False.elim
            apply hbad
            constructor
            · rw [← ss30_pairCoeff01_congr_on3 heq]
              exact h01
            constructor
            · rw [← ss30_pairCoeff02_congr_on3 heq]
              exact h02
            · rw [← ss30_pairCoeff12_congr_on3 heq]
              exact h12
          · by_cases hjk : j = k
            · subst k
              have heq : SS30EqOn3
                  (fun x => phi (f x) (z x))
                  (fun x => phi (ss30PolyPair i j A p q e x) (x j.1)) :=
                ss30_eqOn3_binary phi hf hz
              obtain ⟨B, r, s, t, hpoly⟩ :=
                ss30_binary_bool_poly (fun u v => phi
                  (xor (xor (xor A (p && u)) (q && v)) (e && u && v)) v)
              have hn : SS30PairNormal
                  (fun x => phi (ss30PolyPair i j A p q e x) (x j.1)) :=
                SS30PairNormal.two i j hij B r s t (by
                  intro x hx
                  simpa [ss30PolyPair] using hpoly (x i.1) (x j.1))
              have hbad := ss30_pairNormal_not_full_triangle hn
              apply False.elim
              apply hbad
              constructor
              · rw [← ss30_pairCoeff01_congr_on3 heq]
                exact h01
              constructor
              · rw [← ss30_pairCoeff02_congr_on3 heq]
                exact h02
              · rw [← ss30_pairCoeff12_congr_on3 heq]
                exact h12
            · have heq : SS30EqOn3
                  (fun x => phi (f x) (z x))
                  (fun x => phi (ss30PolyPair i j A p q e x) (x k.1)) :=
                ss30_eqOn3_binary phi hf hz
              have hc := ss30_post_pair_missing_triangle_forces_cubic
                i j k hij hik hjk A p q e phi
                (by rw [← ss30_pairCoeff01_congr_on3 heq]; exact h01)
                (by rw [← ss30_pairCoeff02_congr_on3 heq]; exact h02)
                (by rw [← ss30_pairCoeff12_congr_on3 heq]; exact h12)
              rw [ss30_cubicCoeff012_congr_on3 heq]
              exact hc

set_option maxHeartbeats 2000000 in

/-- Fixed {0,1} -> x2 -> x0/x1 serial calculation. -/
theorem ss30_chain01_2_repeat_forces_cubic
    (pick0 : Bool)
    (A p q e : Bool) (fn1 fn2 : GateFn)
    (h01 : pairCoeff01 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly01 A p q e x) (x 2))
        (if pick0 then x 0 else x 1)) = true)
    (h02 : pairCoeff02 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly01 A p q e x) (x 2))
        (if pick0 then x 0 else x 1)) = true)
    (h12 : pairCoeff12 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly01 A p q e x) (x 2))
        (if pick0 then x 0 else x 1)) = true) :
    cubicCoeff012 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly01 A p q e x) (x 2))
        (if pick0 then x 0 else x 1)) = true := by
  cases fn1 with
  | xorLike a1 =>
      cases fn2 with
      | xorLike a2 =>
            cases pick0 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases a2 <;>
              simp_all [ss30Poly01, pairCoeff01, pairCoeff02,
                topCoeff, updAt, evalGate]
      | andLike a2 b2 c2 =>
            cases pick0 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases a2 <;> cases b2 <;> cases c2 <;>
              simp_all [ss30Poly01, pairCoeff01, pairCoeff02, pairCoeff12,
                topCoeff, updAt, evalGate]
  | andLike a1 b1 c1 =>
      cases fn2 with
      | xorLike a2 =>
            cases pick0 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;>
              simp_all [ss30Poly01, pairCoeff01, pairCoeff02, pairCoeff12,
                cubicCoeff012, topCoeff, updAt, evalGate]
      | andLike a2 b2 c2 =>
            cases pick0 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases b1 <;> cases c1 <;>
            cases a2 <;> cases b2 <;> cases c2 <;>
              simp_all [ss30Poly01, pairCoeff01, pairCoeff02, pairCoeff12,
                cubicCoeff012, topCoeff, updAt, evalGate]

set_option maxHeartbeats 2000000 in

/-- Fixed {0,2} -> x1 -> x0/x2 serial calculation. -/
theorem ss30_chain02_1_repeat_forces_cubic
    (pick0 : Bool)
    (A p q e : Bool) (fn1 fn2 : GateFn)
    (h01 : pairCoeff01 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly02 A p q e x) (x 1))
        (if pick0 then x 0 else x 2)) = true)
    (h02 : pairCoeff02 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly02 A p q e x) (x 1))
        (if pick0 then x 0 else x 2)) = true)
    (h12 : pairCoeff12 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly02 A p q e x) (x 1))
        (if pick0 then x 0 else x 2)) = true) :
    cubicCoeff012 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly02 A p q e x) (x 1))
        (if pick0 then x 0 else x 2)) = true := by
  cases fn1 with
  | xorLike a1 =>
      cases fn2 with
      | xorLike a2 =>
            cases pick0 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases a2 <;>
              simp_all [ss30Poly02, pairCoeff01, topCoeff, updAt, evalGate]
      | andLike a2 b2 c2 =>
            cases pick0 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases a2 <;> cases b2 <;> cases c2 <;>
              simp_all [ss30Poly02, pairCoeff01, pairCoeff02, pairCoeff12,
                topCoeff, updAt, evalGate]
  | andLike a1 b1 c1 =>
      cases fn2 with
      | xorLike a2 =>
            cases pick0 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;>
              simp_all [ss30Poly02, pairCoeff01, pairCoeff02, pairCoeff12,
                cubicCoeff012, topCoeff, updAt, evalGate]
      | andLike a2 b2 c2 =>
            cases pick0 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases b1 <;> cases c1 <;>
            cases a2 <;> cases b2 <;> cases c2 <;>
              simp_all [ss30Poly02, pairCoeff01, pairCoeff02, pairCoeff12,
                cubicCoeff012, topCoeff, updAt, evalGate]

set_option maxHeartbeats 2000000 in

/-- Fixed {1,2} -> x0 -> x1/x2 serial calculation. -/
theorem ss30_chain12_0_repeat_forces_cubic
    (pick1 : Bool)
    (A p q e : Bool) (fn1 fn2 : GateFn)
    (h01 : pairCoeff01 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly12 A p q e x) (x 0))
        (if pick1 then x 1 else x 2)) = true)
    (h02 : pairCoeff02 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly12 A p q e x) (x 0))
        (if pick1 then x 1 else x 2)) = true)
    (h12 : pairCoeff12 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly12 A p q e x) (x 0))
        (if pick1 then x 1 else x 2)) = true) :
    cubicCoeff012 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30Poly12 A p q e x) (x 0))
        (if pick1 then x 1 else x 2)) = true := by
  cases fn1 with
  | xorLike a1 =>
      cases fn2 with
      | xorLike a2 =>
            cases pick1 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases a2 <;>
              simp_all [ss30Poly12, pairCoeff01, topCoeff, updAt, evalGate]
      | andLike a2 b2 c2 =>
            cases pick1 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases a2 <;> cases b2 <;> cases c2 <;>
              simp_all [ss30Poly12, pairCoeff01, pairCoeff02,
                topCoeff, updAt, evalGate]
  | andLike a1 b1 c1 =>
      cases fn2 with
      | xorLike a2 =>
            cases pick1 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;>
              simp_all [ss30Poly12, pairCoeff01, pairCoeff02, pairCoeff12,
                cubicCoeff012, topCoeff, updAt, evalGate]
      | andLike a2 b2 c2 =>
            cases pick1 <;> cases A <;> cases p <;> cases q <;> cases e <;>
            cases a1 <;> cases b1 <;> cases c1 <;>
            cases a2 <;> cases b2 <;> cases c2 <;>
              simp_all [ss30Poly12, pairCoeff01, pairCoeff02, pairCoeff12,
                cubicCoeff012, topCoeff, updAt, evalGate]

/-- Pairwise-distinct, repeat-the-first-pair-variable version. -/
theorem ss30_chain_pair_missing_repeat_left
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (A p q e : Bool) (fn1 fn2 : GateFn)
    (h01 : pairCoeff01 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1)) (x i.1)) = true)
    (h02 : pairCoeff02 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1)) (x i.1)) = true)
    (h12 : pairCoeff12 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1)) (x i.1)) = true) :
    cubicCoeff012 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1)) (x i.1)) = true := by
  rcases ss30_fin3_cases i with hi | hi | hi <;>
  rcases ss30_fin3_cases j with hj | hj | hj <;>
  rcases ss30_fin3_cases k with hk | hk | hk
  all_goals subst i
  all_goals subst j
  all_goals subst k
  all_goals simp at hij hik hjk
  · rw [ss30_polyPair_01 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain01_2_repeat_forces_cubic true A p q e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_02 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain02_1_repeat_forces_cubic true A p q e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_10 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain01_2_repeat_forces_cubic false A q p e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_12 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain12_0_repeat_forces_cubic true A p q e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_20 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain02_1_repeat_forces_cubic false A q p e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_21 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain12_0_repeat_forces_cubic false A q p e fn1 fn2 h01 h02 h12

/-- Pairwise-distinct, repeat-the-second-pair-variable version. -/
theorem ss30_chain_pair_missing_repeat_right
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (A p q e : Bool) (fn1 fn2 : GateFn)
    (h01 : pairCoeff01 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1)) (x j.1)) = true)
    (h02 : pairCoeff02 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1)) (x j.1)) = true)
    (h12 : pairCoeff12 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1)) (x j.1)) = true) :
    cubicCoeff012 (fun x =>
      evalGate fn2
        (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1)) (x j.1)) = true := by
  rcases ss30_fin3_cases i with hi | hi | hi <;>
  rcases ss30_fin3_cases j with hj | hj | hj <;>
  rcases ss30_fin3_cases k with hk | hk | hk
  all_goals subst i
  all_goals subst j
  all_goals subst k
  all_goals simp at hij hik hjk
  · rw [ss30_polyPair_01 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain01_2_repeat_forces_cubic false A p q e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_02 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain02_1_repeat_forces_cubic false A p q e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_10 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain01_2_repeat_forces_cubic true A q p e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_12 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain12_0_repeat_forces_cubic false A p q e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_20 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain02_1_repeat_forces_cubic true A q p e fn1 fn2 h01 h02 h12
  · rw [ss30_polyPair_21 A p q e] at h01 h02 h12 ⊢
    exact ss30_chain12_0_repeat_forces_cubic true A q p e fn1 fn2 h01 h02 h12

/-- The three pairwise-distinct elements of `Fin 3` exhaust it. -/
theorem ss30_fin3_exhaust_of_three_distinct
    (i j k l : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    l = i ∨ l = j ∨ l = k := by
  have hijv : i.1 ≠ j.1 := by
    intro h
    exact hij (Fin.ext h)
  have hikv : i.1 ≠ k.1 := by
    intro h
    exact hik (Fin.ext h)
  have hjkv : j.1 ≠ k.1 := by
    intro h
    exact hjk (Fin.ext h)
  have hv : l.1 = i.1 ∨ l.1 = j.1 ∨ l.1 = k.1 := by omega
  rcases hv with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- The triangle=>cubic property is invariant under equality on supported
    three-coordinate assignments. -/
theorem ss30_triangleCubic_congr_on3
    {f g : (Nat → Bool) → Bool}
    (hfg : SS30EqOn3 f g)
    (hg : SS30TriangleCubic g) :
    SS30TriangleCubic f := by
  intro h01 h02 h12
  have h01' : pairCoeff01 g = true := by
    rw [← ss30_pairCoeff01_congr_on3 hfg]
    exact h01
  have h02' : pairCoeff02 g = true := by
    rw [← ss30_pairCoeff02_congr_on3 hfg]
    exact h02
  have h12' : pairCoeff12 g = true := by
    rw [← ss30_pairCoeff12_congr_on3 hfg]
    exact h12
  have hc := hg h01' h02' h12'
  rw [ss30_cubicCoeff012_congr_on3 hfg]
  exact hc

/-- Serial closure: starting from any at-most-two-coordinate normal, feeding
    one raw atom through an arbitrary gate and then a second raw atom through
    another arbitrary gate cannot realize a full quadratic triangle with zero
    cubic coefficient. -/
theorem ss30_chain_pairNormal_atoms_tc
    {f z w : (Nat → Bool) → Bool}
    (hf : SS30PairNormal f)
    (hz : SS30AtomNormal z)
    (hw : SS30AtomNormal w)
    (fn1 fn2 : GateFn) :
    SS30TriangleCubic
      (fun x => evalGate fn2 (evalGate fn1 (f x) (z x)) (w x)) := by
  cases hf with
  | one i A p hf =>
      have hgNormal : SS30PairNormal (fun x => evalGate fn1 (f x) (z x)) := by
        cases hz with
        | const bz hz =>
            obtain ⟨B, r, hphi⟩ :=
              ss30_unary_bool_affine
                (fun y => evalGate fn1 (xor A (p && y)) bz)
            exact SS30PairNormal.one i B r (by
              intro x hx
              dsimp only
              rw [hf x hx, hz x hx]
              simpa [ss30PolyAt] using hphi (x i.1))
        | var k hz =>
            by_cases hik : i = k
            · subst k
              obtain ⟨B, r, hphi⟩ :=
                ss30_unary_bool_affine
                  (fun y => evalGate fn1 (xor A (p && y)) y)
              exact SS30PairNormal.one i B r (by
                intro x hx
                dsimp only
                rw [hf x hx, hz x hx]
                simpa [ss30PolyAt] using hphi (x i.1))
            · obtain ⟨B, r, s, t, hphi⟩ :=
                ss30_binary_bool_poly
                  (fun u v => evalGate fn1 (xor A (p && u)) v)
              exact SS30PairNormal.two i k hik B r s t (by
                intro x hx
                dsimp only
                rw [hf x hx, hz x hx]
                simpa [ss30PolyAt, ss30PolyPair] using
                  hphi (x i.1) (x k.1))
      exact ss30_pairNormal_post_atom_tc hgNormal hw
        (fun u v => evalGate fn2 u v)
  | two i j hij A p q e hf =>
      cases hz with
      | const bz hz =>
          obtain ⟨B, r, s, t, hphi⟩ :=
            ss30_binary_bool_poly (fun u v =>
              evalGate fn1
                (xor (xor (xor A (p && u)) (q && v)) (e && u && v)) bz)
          have hgNormal : SS30PairNormal
              (fun x => evalGate fn1 (f x) (z x)) :=
            SS30PairNormal.two i j hij B r s t (by
              intro x hx
              dsimp only
              rw [hf x hx, hz x hx]
              simpa [ss30PolyPair] using hphi (x i.1) (x j.1))
          exact ss30_pairNormal_post_atom_tc hgNormal hw
            (fun u v => evalGate fn2 u v)
      | var k hz =>
          by_cases hik : i = k
          · subst k
            obtain ⟨B, r, s, t, hphi⟩ :=
              ss30_binary_bool_poly (fun u v =>
                evalGate fn1
                  (xor (xor (xor A (p && u)) (q && v)) (e && u && v)) u)
            have hgNormal : SS30PairNormal
                (fun x => evalGate fn1 (f x) (z x)) :=
              SS30PairNormal.two i j hij B r s t (by
                intro x hx
                dsimp only
                rw [hf x hx, hz x hx]
                simpa [ss30PolyPair] using hphi (x i.1) (x j.1))
            exact ss30_pairNormal_post_atom_tc hgNormal hw
              (fun u v => evalGate fn2 u v)
          · by_cases hjk : j = k
            · subst k
              obtain ⟨B, r, s, t, hphi⟩ :=
                ss30_binary_bool_poly (fun u v =>
                  evalGate fn1
                    (xor (xor (xor A (p && u)) (q && v)) (e && u && v)) v)
              have hgNormal : SS30PairNormal
                  (fun x => evalGate fn1 (f x) (z x)) :=
                SS30PairNormal.two i j hij B r s t (by
                  intro x hx
                  dsimp only
                  rw [hf x hx, hz x hx]
                  simpa [ss30PolyPair] using hphi (x i.1) (x j.1))
              exact ss30_pairNormal_post_atom_tc hgNormal hw
                (fun u v => evalGate fn2 u v)
            · cases hw with
              | const bw hw =>
                  let rho : Bool → Bool → Bool :=
                    fun u v => evalGate fn2 (evalGate fn1 u v) bw
                  have hnorm : SS30EqOn3
                      (fun x => evalGate fn2 (evalGate fn1 (f x) (z x)) (w x))
                      (fun x => rho (f x) (z x)) := by
                    intro x hx
                    dsimp only [rho]
                    rw [hw x hx]
                  exact ss30_triangleCubic_congr_on3 hnorm
                    (ss30_pairNormal_post_atom_tc
                      (SS30PairNormal.two i j hij A p q e hf)
                      (SS30AtomNormal.var k hz) rho)
              | var l hw =>
                  rcases ss30_fin3_exhaust_of_three_distinct
                    i j k l hij hik hjk with hli | hlj | hlk
                  · subst l
                    have hnorm : SS30EqOn3
                        (fun x => evalGate fn2 (evalGate fn1 (f x) (z x)) (w x))
                          (fun x => evalGate fn2
                            (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1))
                            (x i.1)) := by
                      exact ss30_eqOn3_binary
                        (fun u v => evalGate fn2 u v)
                        (ss30_eqOn3_binary (fun u v => evalGate fn1 u v) hf hz)
                        hw
                    apply ss30_triangleCubic_congr_on3 hnorm
                    intro h01 h02 h12
                    exact ss30_chain_pair_missing_repeat_left
                      i j k hij hik hjk A p q e fn1 fn2 h01 h02 h12
                  · subst l
                    have hnorm : SS30EqOn3
                        (fun x => evalGate fn2 (evalGate fn1 (f x) (z x)) (w x))
                          (fun x => evalGate fn2
                            (evalGate fn1 (ss30PolyPair i j A p q e x) (x k.1))
                            (x j.1)) := by
                      exact ss30_eqOn3_binary
                        (fun u v => evalGate fn2 u v)
                        (ss30_eqOn3_binary (fun u v => evalGate fn1 u v) hf hz)
                        hw
                    apply ss30_triangleCubic_congr_on3 hnorm
                    intro h01 h02 h12
                    exact ss30_chain_pair_missing_repeat_right
                      i j k hij hik hjk A p q e fn1 fn2 h01 h02 h12
                  · subst l
                    let rho : Bool → Bool → Bool :=
                      fun u v => evalGate fn2 (evalGate fn1 u v) v
                    have hnorm : SS30EqOn3
                        (fun x => evalGate fn2 (evalGate fn1 (f x) (z x)) (w x))
                        (fun x => rho (f x) (z x)) := by
                      intro x hx
                      dsimp only [rho]
                      rw [hw x hx, hz x hx]
                    exact ss30_triangleCubic_congr_on3 hnorm
                      (ss30_pairNormal_post_atom_tc
                        (SS30PairNormal.two i j hij A p q e hf)
                        (SS30AtomNormal.var k hz) rho)

/-- A raw one-gate normal remembering whether its genuine two-variable edge
    comes from an AND (`mark=true`) or an XOR (`mark=false`). -/
inductive SS30MarkedNormal
    (mark : Bool) (f : (Nat → Bool) → Bool) : Prop
  | one (i : Fin 3) (A p : Bool)
      (h : SS30EqOn3 f (ss30PolyAt i A p)) : SS30MarkedNormal mark f
  | two (i j : Fin 3) (hij : i ≠ j) (A p q : Bool)
      (h : SS30EqOn3 f (ss30PolyPair i j A p q mark)) :
      SS30MarkedNormal mark f

/-- XOR raw normal -> marked normal with no quadratic edge. -/
theorem ss30_marked_of_rawXor
    {f : (Nat → Bool) → Bool} (h : SS30RawXorNormal f) :
    SS30MarkedNormal false f := by
  cases h with
  | one i A p h => exact SS30MarkedNormal.one i A p h
  | two i j hij A p q h => exact SS30MarkedNormal.two i j hij A p q h

/-- AND raw normal -> marked normal with its genuine quadratic edge. -/
theorem ss30_marked_of_rawAnd
    {f : (Nat → Bool) → Bool} (h : SS30RawAndNormal f) :
    SS30MarkedNormal true f := by
  cases h with
  | one i A p h => exact SS30MarkedNormal.one i A p h
  | two i j hij A p q h => exact SS30MarkedNormal.two i j hij A p q h

/-- Forget the mark. -/
theorem ss30_pairNormal_of_marked
    {m : Bool} {f : (Nat → Bool) → Bool}
    (h : SS30MarkedNormal m f) : SS30PairNormal f := by
  cases h with
  | one i A p h => exact SS30PairNormal.one i A p h
  | two i j hij A p q h => exact SS30PairNormal.two i j hij A p q m h

/-- Biased final AND of a one-coordinate factor and an arbitrary pair normal
    has triangle=>cubic. -/
theorem ss30_finalAnd_one_pair_tc
    (i : Fin 3) (A p : Bool)
    {g : (Nat → Bool) → Bool} (hg : SS30PairNormal g)
    (a b c : Bool) :
    SS30TriangleCubic
      (fun x => evalGate (.andLike a b c) (ss30PolyAt i A p x) (g x)) := by
  cases hg with
  | one j B q hg =>
      by_cases hij : i = j
      · subst j
        have heq : SS30EqOn3
            (fun x => evalGate (.andLike a b c) (ss30PolyAt i A p x) (g x))
            (fun x => evalGate (.andLike a b c)
              (ss30PolyAt i A p x) (ss30PolyAt i B q x)) :=
          ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v)
            (by intro x hx; rfl) hg
        have hn := ss30_pairNormal_of_unary_coord i
          (fun y => evalGate (.andLike a b c)
            (xor A (p && y)) (xor B (q && y)))
        exact ss30_triangleCubic_congr_on3 heq
          (by
            intro h01 h02 h12
            exact False.elim
              (ss30_pairNormal_not_full_triangle hn ⟨h01, h02, h12⟩))
      · have heq : SS30EqOn3
            (fun x => evalGate (.andLike a b c) (ss30PolyAt i A p x) (g x))
            (fun x => evalGate (.andLike a b c)
              (ss30PolyAt i A p x) (ss30PolyAt j B q x)) :=
          ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v)
            (by intro x hx; rfl) hg
        have hn := ss30_pairNormal_of_binary_coords i j hij
          (fun u v => evalGate (.andLike a b c)
            (xor A (p && u)) (xor B (q && v)))
        exact ss30_triangleCubic_congr_on3 heq
          (by
            intro h01 h02 h12
            exact False.elim
              (ss30_pairNormal_not_full_triangle hn ⟨h01, h02, h12⟩))
  | two j k hjk B r s e hg =>
      by_cases hij : i = j
      · subst j
        have heq : SS30EqOn3
            (fun x => evalGate (.andLike a b c) (ss30PolyAt i A p x) (g x))
            (fun x => evalGate (.andLike a b c)
              (ss30PolyAt i A p x) (ss30PolyPair i k B r s e x)) :=
          ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v)
            (by intro x hx; rfl) hg
        obtain ⟨C, u, v, t, hpoly⟩ := ss30_binary_bool_poly
          (fun y z => evalGate (.andLike a b c)
            (xor A (p && y))
            (xor (xor (xor B (r && y)) (s && z)) (e && y && z)))
        have hn : SS30PairNormal
            (fun x => evalGate (.andLike a b c)
              (ss30PolyAt i A p x) (ss30PolyPair i k B r s e x)) :=
          SS30PairNormal.two i k hjk C u v t (by
            intro x hx
            simpa [ss30PolyAt, ss30PolyPair] using
              hpoly (x i.1) (x k.1))
        exact ss30_triangleCubic_congr_on3 heq
          (by intro h01 h02 h12
              exact False.elim
                (ss30_pairNormal_not_full_triangle hn ⟨h01, h02, h12⟩))
      · by_cases hik : i = k
        · subst k
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c) (ss30PolyAt i A p x) (g x))
              (fun x => evalGate (.andLike a b c)
                (ss30PolyAt i A p x) (ss30PolyPair j i B r s e x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v)
              (by intro x hx; rfl) hg
          obtain ⟨C, u, v, t, hpoly⟩ := ss30_binary_bool_poly
            (fun y z => evalGate (.andLike a b c)
              (xor A (p && z))
              (xor (xor (xor B (r && y)) (s && z)) (e && y && z)))
          have hn : SS30PairNormal
              (fun x => evalGate (.andLike a b c)
                (ss30PolyAt i A p x) (ss30PolyPair j i B r s e x)) :=
            SS30PairNormal.two j i hjk C u v t (by
              intro x hx
              simpa [ss30PolyAt, ss30PolyPair] using
                hpoly (x j.1) (x i.1))
          exact ss30_triangleCubic_congr_on3 heq
            (by intro h01 h02 h12
                exact False.elim
                  (ss30_pairNormal_not_full_triangle hn ⟨h01, h02, h12⟩))
        · have hiDistinct : i ≠ j := hij
          have hkDistinct : i ≠ k := hik
          -- The one-coordinate factor is the missing coordinate of the pair.
          have hpair : SS30PairNormal
              (fun x => ss30PolyPair j k B r s e x) :=
            SS30PairNormal.two j k hjk B r s e (by intro x hx; rfl)
          let phi : Bool → Bool → Bool :=
            fun u z => evalGate (.andLike a b c) (xor A (p && z)) u
          have htc : SS30TriangleCubic
              (fun x => phi (ss30PolyPair j k B r s e x) (x i.1)) := by
            exact ss30_pairNormal_post_atom_tc hpair
              (SS30AtomNormal.var i (by intro x hx; rfl)) phi
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c) (ss30PolyAt i A p x) (g x))
              (fun x => phi (ss30PolyPair j k B r s e x) (x i.1)) := by
            intro x hx
            dsimp only [phi]
            rw [hg x hx]
            rfl
          exact ss30_triangleCubic_congr_on3 heq htc

/-- Canonicalize an arbitrary distinct two-coordinate polynomial to one of the
    three unordered supports {0,1}, {0,2}, {1,2}. -/
inductive SS30FixedPair (e : Bool) (f : (Nat → Bool) → Bool) : Prop
  | p01 (A p q : Bool)
      (h : SS30EqOn3 f (ss30Poly01 A p q e)) : SS30FixedPair e f
  | p02 (A p q : Bool)
      (h : SS30EqOn3 f (ss30Poly02 A p q e)) : SS30FixedPair e f
  | p12 (A p q : Bool)
      (h : SS30EqOn3 f (ss30Poly12 A p q e)) : SS30FixedPair e f

/-- Pair normalization into unordered support coordinates. -/
theorem ss30_fixedPair_of_polyPair
    (i j : Fin 3) (hij : i ≠ j) (A p q e : Bool) :
    SS30FixedPair e (ss30PolyPair i j A p q e) := by
  rcases ss30_fin3_cases i with hi | hi | hi <;>
  rcases ss30_fin3_cases j with hj | hj | hj
  all_goals subst i
  all_goals subst j
  all_goals simp at hij
  · exact SS30FixedPair.p01 A p q (by
      intro x hx
      rw [ss30_polyPair_01 A p q e])
  · exact SS30FixedPair.p02 A p q (by
      intro x hx
      rw [ss30_polyPair_02 A p q e])
  · exact SS30FixedPair.p01 A q p (by
      intro x hx
      rw [ss30_polyPair_10 A p q e])
  · exact SS30FixedPair.p12 A p q (by
      intro x hx
      rw [ss30_polyPair_12 A p q e])
  · exact SS30FixedPair.p02 A q p (by
      intro x hx
      rw [ss30_polyPair_20 A p q e])
  · exact SS30FixedPair.p12 A q p (by
      intro x hx
      rw [ss30_polyPair_21 A p q e])

/-- Two genuine pair factors through a biased final AND: if at least one
    factor carries its own quadratic edge, full triangle forces cubic. -/
theorem ss30_finalAnd_two_pairs_marked_tc
    (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l)
    (A p q m B r s n a b c : Bool)
    (hedge : m || n = true) :
    SS30TriangleCubic
      (fun x => evalGate (.andLike a b c)
        (ss30PolyPair i j A p q m x)
        (ss30PolyPair k l B r s n x)) := by
  let F := ss30PolyPair i j A p q m
  let G := ss30PolyPair k l B r s n
  have hF := ss30_fixedPair_of_polyPair i j hij A p q m
  have hG := ss30_fixedPair_of_polyPair k l hkl B r s n
  cases hF with
  | p01 A p q hF =>
      cases hG with
      | p01 B r s hG =>
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c)
                (F x)
                (G x))
              (fun x => evalGate (.andLike a b c)
                (ss30Poly01 A p q m x) (ss30Poly01 B r s n x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v) hF hG
          exact ss30_triangleCubic_congr_on3 heq (by
            intro h01 h02 h12
            have ht := ss30_finalAnd_coeff_transfer
              (ss30Poly01 A p q m) (ss30Poly01 (xor A a) p q m)
              (ss30Poly01 B r s n) (ss30Poly01 (xor B b) r s n)
              a b c
              (fun x => by
                simpa [ss30Poly01, ss30PolyPair] using
                  ss30_polyPair_xor_const ⟨0, by omega⟩ ⟨1, by omega⟩ A p q m a x)
              (fun x => by
                simpa [ss30Poly01, ss30PolyPair] using
                  ss30_polyPair_xor_const ⟨0, by omega⟩ ⟨1, by omega⟩ B r s n b x)
            have hm := ss30_same01_missing02
              (xor A a) p q m (xor B b) r s n
            have hp : pairCoeff02
                (fun x => ss30Poly01 (xor A a) p q m x &&
                  ss30Poly01 (xor B b) r s n x) = true := by
              rw [← ht.2.1]
              exact h02
            exact False.elim (Bool.noConfusion (hm.symm.trans hp)))
      | p02 B r s hG =>
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c)
                (F x)
                (G x))
              (fun x => evalGate (.andLike a b c)
                (ss30Poly01 A p q m x) (ss30Poly02 B r s n x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v) hF hG
          exact ss30_triangleCubic_congr_on3 heq (by
            intro h01 h02 h12
            exact ss30_finalAnd_shared0_forces_cubic
              A p q m B r s n a b c hedge h12)
      | p12 B r s hG =>
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c)
                (F x)
                (G x))
              (fun x => evalGate (.andLike a b c)
                (ss30Poly01 A p q m x) (ss30Poly12 B r s n x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v) hF hG
          exact ss30_triangleCubic_congr_on3 heq (by
            intro h01 h02 h12
            exact ss30_finalAnd_shared1_forces_cubic
              A p q m B r s n a b c hedge h02)
  | p02 A p q hF =>
      cases hG with
      | p01 B r s hG =>
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c)
                (F x)
                (G x))
              (fun x => evalGate (.andLike a b c)
                (ss30Poly02 A p q m x) (ss30Poly01 B r s n x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v) hF hG
          exact ss30_triangleCubic_congr_on3 heq (by
            intro h01 h02 h12
            -- Swap the two AND inputs and their input biases.
            have hs : ∀ x,
                evalGate (.andLike a b c)
                  (ss30Poly02 A p q m x) (ss30Poly01 B r s n x) =
                evalGate (.andLike b a c)
                  (ss30Poly01 B r s n x) (ss30Poly02 A p q m x) := by
              intro x
              cases a <;> cases b <;>
              cases ss30Poly02 A p q m x <;>
              cases ss30Poly01 B r s n x <;> rfl
            have h01' : pairCoeff01 (fun x => evalGate (.andLike b a c)
                (ss30Poly01 B r s n x) (ss30Poly02 A p q m x)) = true := by
              rw [← pairCoeff01_congr hs]
              exact h01
            have h02' : pairCoeff02 (fun x => evalGate (.andLike b a c)
                (ss30Poly01 B r s n x) (ss30Poly02 A p q m x)) = true := by
              rw [← pairCoeff02_congr hs]
              exact h02
            have h12' : pairCoeff12 (fun x => evalGate (.andLike b a c)
                (ss30Poly01 B r s n x) (ss30Poly02 A p q m x)) = true := by
              rw [← pairCoeff12_congr hs]
              exact h12
            have hc := ss30_finalAnd_shared0_forces_cubic
              B r s n A p q m b a c (by simpa [Bool.or_comm] using hedge) h12'
            rw [cubicCoeff012_congr hs]
            exact hc)
      | p02 B r s hG =>
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c)
                (F x)
                (G x))
              (fun x => evalGate (.andLike a b c)
                (ss30Poly02 A p q m x) (ss30Poly02 B r s n x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v) hF hG
          exact ss30_triangleCubic_congr_on3 heq (by
            intro h01 h02 h12
            have ht := ss30_finalAnd_coeff_transfer
              (ss30Poly02 A p q m) (ss30Poly02 (xor A a) p q m)
              (ss30Poly02 B r s n) (ss30Poly02 (xor B b) r s n)
              a b c
              (fun x => by
                simpa [ss30Poly02, ss30PolyPair] using
                  ss30_polyPair_xor_const ⟨0, by omega⟩ ⟨2, by omega⟩ A p q m a x)
              (fun x => by
                simpa [ss30Poly02, ss30PolyPair] using
                  ss30_polyPair_xor_const ⟨0, by omega⟩ ⟨2, by omega⟩ B r s n b x)
            have hm := ss30_same02_missing01
              (xor A a) p q m (xor B b) r s n
            have hp : pairCoeff01
                (fun x => ss30Poly02 (xor A a) p q m x &&
                  ss30Poly02 (xor B b) r s n x) = true := by
              rw [← ht.1]
              exact h01
            exact False.elim (Bool.noConfusion (hm.symm.trans hp)))
      | p12 B r s hG =>
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c)
                (F x)
                (G x))
              (fun x => evalGate (.andLike a b c)
                (ss30Poly02 A p q m x) (ss30Poly12 B r s n x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v) hF hG
          exact ss30_triangleCubic_congr_on3 heq (by
            intro h01 h02 h12
            exact ss30_finalAnd_shared2_forces_cubic
              A p q m B r s n a b c hedge h01)
  | p12 A p q hF =>
      cases hG with
      | p01 B r s hG =>
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c)
                (F x)
                (G x))
              (fun x => evalGate (.andLike a b c)
                (ss30Poly12 A p q m x) (ss30Poly01 B r s n x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v) hF hG
          exact ss30_triangleCubic_congr_on3 heq (by
            intro h01 h02 h12
            have hs : ∀ x,
                evalGate (.andLike a b c)
                  (ss30Poly12 A p q m x) (ss30Poly01 B r s n x) =
                evalGate (.andLike b a c)
                  (ss30Poly01 B r s n x) (ss30Poly12 A p q m x) := by
              intro x
              cases a <;> cases b <;>
              cases ss30Poly12 A p q m x <;>
              cases ss30Poly01 B r s n x <;> rfl
            have h02' : pairCoeff02 (fun x => evalGate (.andLike b a c)
                (ss30Poly01 B r s n x) (ss30Poly12 A p q m x)) = true := by
              rw [← pairCoeff02_congr hs]
              exact h02
            have hc := ss30_finalAnd_shared1_forces_cubic
              B r s n A p q m b a c (by simpa [Bool.or_comm] using hedge) h02'
            rw [cubicCoeff012_congr hs]
            exact hc)
      | p02 B r s hG =>
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c)
                (F x)
                (G x))
              (fun x => evalGate (.andLike a b c)
                (ss30Poly12 A p q m x) (ss30Poly02 B r s n x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v) hF hG
          exact ss30_triangleCubic_congr_on3 heq (by
            intro h01 h02 h12
            have hs : ∀ x,
                evalGate (.andLike a b c)
                  (ss30Poly12 A p q m x) (ss30Poly02 B r s n x) =
                evalGate (.andLike b a c)
                  (ss30Poly02 B r s n x) (ss30Poly12 A p q m x) := by
              intro x
              cases a <;> cases b <;>
              cases ss30Poly12 A p q m x <;>
              cases ss30Poly02 B r s n x <;> rfl
            have h01' : pairCoeff01 (fun x => evalGate (.andLike b a c)
                (ss30Poly02 B r s n x) (ss30Poly12 A p q m x)) = true := by
              rw [← pairCoeff01_congr hs]
              exact h01
            have hc := ss30_finalAnd_shared2_forces_cubic
              B r s n A p q m b a c (by simpa [Bool.or_comm] using hedge) h01'
            rw [cubicCoeff012_congr hs]
            exact hc)
      | p12 B r s hG =>
          have heq : SS30EqOn3
              (fun x => evalGate (.andLike a b c)
                (F x)
                (G x))
              (fun x => evalGate (.andLike a b c)
                (ss30Poly12 A p q m x) (ss30Poly12 B r s n x)) :=
            ss30_eqOn3_binary (fun u v => evalGate (.andLike a b c) u v) hF hG
          exact ss30_triangleCubic_congr_on3 heq (by
            intro h01 h02 h12
            have ht := ss30_finalAnd_coeff_transfer
              (ss30Poly12 A p q m) (ss30Poly12 (xor A a) p q m)
              (ss30Poly12 B r s n) (ss30Poly12 (xor B b) r s n)
              a b c
              (fun x => by
                simpa [ss30Poly12, ss30PolyPair] using
                  ss30_polyPair_xor_const ⟨1, by omega⟩ ⟨2, by omega⟩ A p q m a x)
              (fun x => by
                simpa [ss30Poly12, ss30PolyPair] using
                  ss30_polyPair_xor_const ⟨1, by omega⟩ ⟨2, by omega⟩ B r s n b x)
            have hm := ss30_same12_missing01
              (xor A a) p q m (xor B b) r s n
            have hp : pairCoeff01
                (fun x => ss30Poly12 (xor A a) p q m x &&
                  ss30Poly12 (xor B b) r s n x) = true := by
              rw [← ht.1]
              exact h01
            exact False.elim (Bool.noConfusion (hm.symm.trans hp)))

/-- Biased final AND of two marked raw-gate normals.  `m || n = true`
    excludes exactly the bad XOR×XOR preparation. -/
theorem ss30_finalAnd_marked_tc
    {f g : (Nat → Bool) → Bool} {m n : Bool}
    (hf : SS30MarkedNormal m f) (hg : SS30MarkedNormal n g)
    (hedge : m || n = true) (a b c : Bool) :
    SS30TriangleCubic
      (fun x => evalGate (.andLike a b c) (f x) (g x)) := by
  cases hf with
  | one i A p hf =>
      have htc := ss30_finalAnd_one_pair_tc i A p
        (ss30_pairNormal_of_marked hg) a b c
      exact ss30_triangleCubic_congr_on3
        (ss30_eqOn3_binary
          (fun u v => evalGate (.andLike a b c) u v)
          hf (by intro x hx; rfl)) htc
  | two i j hij A p q hf =>
      cases hg with
      | one k B r hg =>
          have hpair : SS30PairNormal
              (ss30PolyPair i j A p q m) :=
            SS30PairNormal.two i j hij A p q m (by
              intro x hx
              rfl)
          have htc := ss30_finalAnd_one_pair_tc k B r
            hpair b a c
          have heqSwap : SS30EqOn3
              (fun x => evalGate (.andLike a b c) (f x) (g x))
              (fun x => evalGate (.andLike b a c)
                (ss30PolyAt k B r x) (ss30PolyPair i j A p q m x)) := by
            intro x hx
            dsimp only
            rw [hf x hx, hg x hx]
            cases a <;> cases b <;>
            cases ss30PolyPair i j A p q m x <;>
            cases ss30PolyAt k B r x <;> rfl
          exact ss30_triangleCubic_congr_on3 heqSwap htc
      | two k l hkl B r s hg =>
          have htc := ss30_finalAnd_two_pairs_marked_tc
            i j k l hij hkl A p q m B r s n a b c hedge
          exact ss30_triangleCubic_congr_on3
            (ss30_eqOn3_binary
              (fun u v => evalGate (.andLike a b c) u v) hf hg) htc

/-- Canonical support normal for a raw AND gate.  A genuine two-coordinate
    branch always has its one quadratic edge present. -/
inductive SS30FixedAndNormal (f : (Nat → Bool) → Bool) : Prop
  | one0 (A p : Bool) (h : SS30EqOn3 f (ss30Poly0 A p)) : SS30FixedAndNormal f
  | one1 (A p : Bool) (h : SS30EqOn3 f (ss30Poly1 A p)) : SS30FixedAndNormal f
  | one2 (A p : Bool) (h : SS30EqOn3 f (ss30Poly2 A p)) : SS30FixedAndNormal f
  | p01 (A p q : Bool) (h : SS30EqOn3 f (ss30Poly01 A p q true)) : SS30FixedAndNormal f
  | p02 (A p q : Bool) (h : SS30EqOn3 f (ss30Poly02 A p q true)) : SS30FixedAndNormal f
  | p12 (A p q : Bool) (h : SS30EqOn3 f (ss30Poly12 A p q true)) : SS30FixedAndNormal f

/-- Normalize a raw AND gate to fixed coordinate support. -/
theorem ss30_fixedAnd_of_rawAnd
    {f : (Nat → Bool) → Bool} (h : SS30RawAndNormal f) :
    SS30FixedAndNormal f := by
  cases h with
  | one i A p h =>
      rcases ss30_fin3_cases i with hi | hi | hi
      · subst i
        exact SS30FixedAndNormal.one0 A p (by
          intro x hx
          rw [h x hx]
          rfl)
      · subst i
        exact SS30FixedAndNormal.one1 A p (by
          intro x hx
          rw [h x hx]
          rfl)
      · subst i
        exact SS30FixedAndNormal.one2 A p (by
          intro x hx
          rw [h x hx]
          rfl)
  | two i j hij A p q h =>
      have hf := ss30_fixedPair_of_polyPair i j hij A p q true
      cases hf with
      | p01 B r s hf =>
          exact SS30FixedAndNormal.p01 B r s (by
            intro x hx
            rw [h x hx, hf x hx])
      | p02 B r s hf =>
          exact SS30FixedAndNormal.p02 B r s (by
            intro x hx
            rw [h x hx, hf x hx])
      | p12 B r s hf =>
          exact SS30FixedAndNormal.p12 B r s (by
            intro x hx
            rw [h x hx, hf x hx])

/-- Quadratic-support profile of a raw AND one-gate function: either no
    quadratic edge (degenerate/unary) or exactly one of the three pair edges. -/
def SS30QOneEdge (f : (Nat → Bool) → Bool) : Prop :=
  (pairCoeff01 f = false ∧ pairCoeff02 f = false ∧ pairCoeff12 f = false) ∨
  (pairCoeff01 f = true  ∧ pairCoeff02 f = false ∧ pairCoeff12 f = false) ∨
  (pairCoeff01 f = false ∧ pairCoeff02 f = true  ∧ pairCoeff12 f = false) ∨
  (pairCoeff01 f = false ∧ pairCoeff02 f = false ∧ pairCoeff12 f = true)

/-- A raw AND gate has at most one quadratic support edge. -/
theorem ss30_rawAnd_qOneEdge
    {f : (Nat → Bool) → Bool} (hf : SS30RawAndNormal f) :
    SS30QOneEdge f := by
  have hF := ss30_fixedAnd_of_rawAnd hf
  cases hF with
  | one0 A p h =>
      left
      have h01 := ss30_pairCoeff01_congr_on3 h
      have h02 := ss30_pairCoeff02_congr_on3 h
      have h12 := ss30_pairCoeff12_congr_on3 h
      constructor
      · rw [h01]
        simp [ss30Poly0, pairCoeff01, topCoeff, updAt]
      constructor
      · rw [h02]
        simp [ss30Poly0, pairCoeff02, topCoeff, updAt]
      · rw [h12]
        simp [ss30Poly0, pairCoeff12, topCoeff]
  | one1 A p h =>
      left
      have h01 := ss30_pairCoeff01_congr_on3 h
      have h02 := ss30_pairCoeff02_congr_on3 h
      have h12 := ss30_pairCoeff12_congr_on3 h
      constructor
      · rw [h01]
        simp [ss30Poly1, pairCoeff01, topCoeff, updAt]
      constructor
      · rw [h02]
        simp [ss30Poly1, pairCoeff02, topCoeff]
      · rw [h12]
        simp [ss30Poly1, pairCoeff12, topCoeff, updAt]
  | one2 A p h =>
      left
      have h01 := ss30_pairCoeff01_congr_on3 h
      have h02 := ss30_pairCoeff02_congr_on3 h
      have h12 := ss30_pairCoeff12_congr_on3 h
      constructor
      · rw [h01]
        simp [ss30Poly2, pairCoeff01, topCoeff, updAt]
      constructor
      · rw [h02]
        simp [ss30Poly2, pairCoeff02, topCoeff, updAt]
      · rw [h12]
        simp [ss30Poly2, pairCoeff12, topCoeff, updAt]
  | p01 A p q h =>
      right; left
      have h01 := ss30_pairCoeff01_congr_on3 h
      have h02 := ss30_pairCoeff02_congr_on3 h
      have h12 := ss30_pairCoeff12_congr_on3 h
      constructor
      · rw [h01]
        cases A <;> cases p <;> cases q <;>
          simp [ss30Poly01, pairCoeff01, topCoeff, updAt]
      constructor
      · rw [h02]
        cases A <;> cases p <;> cases q <;>
          simp [ss30Poly01, pairCoeff02, topCoeff, updAt]
      · rw [h12]
        cases A <;> cases p <;> cases q <;>
          simp [ss30Poly01, pairCoeff12, topCoeff, updAt]
  | p02 A p q h =>
      right; right; left
      have h01 := ss30_pairCoeff01_congr_on3 h
      have h02 := ss30_pairCoeff02_congr_on3 h
      have h12 := ss30_pairCoeff12_congr_on3 h
      constructor
      · rw [h01]
        cases A <;> cases p <;> cases q <;>
          simp [ss30Poly02, pairCoeff01, topCoeff, updAt]
      constructor
      · rw [h02]
        cases A <;> cases p <;> cases q <;>
          simp [ss30Poly02, pairCoeff02, topCoeff, updAt]
      · rw [h12]
        cases A <;> cases p <;> cases q <;>
          simp [ss30Poly02, pairCoeff12, topCoeff, updAt]
  | p12 A p q h =>
      right; right; right
      have h01 := ss30_pairCoeff01_congr_on3 h
      have h02 := ss30_pairCoeff02_congr_on3 h
      have h12 := ss30_pairCoeff12_congr_on3 h
      constructor
      · rw [h01]
        cases A <;> cases p <;> cases q <;>
          simp [ss30Poly12, pairCoeff01, topCoeff, updAt]
      constructor
      · rw [h02]
        cases A <;> cases p <;> cases q <;>
          simp [ss30Poly12, pairCoeff02, topCoeff, updAt]
      · rw [h12]
        cases A <;> cases p <;> cases q <;>
          simp [ss30Poly12, pairCoeff12, topCoeff, updAt]

/-- Pair coefficients of a biased XOR are the XORs of the operand pair
    coefficients. -/
theorem ss30_xorLike_pair_coeffs
    (f g : (Nat → Bool) → Bool) (bias : Bool) :
    pairCoeff01 (fun x => evalGate (.xorLike bias) (f x) (g x)) =
        xor (pairCoeff01 f) (pairCoeff01 g) ∧
    pairCoeff02 (fun x => evalGate (.xorLike bias) (f x) (g x)) =
        xor (pairCoeff02 f) (pairCoeff02 g) ∧
    pairCoeff12 (fun x => evalGate (.xorLike bias) (f x) (g x)) =
        xor (pairCoeff12 f) (pairCoeff12 g) := by
  have hpoint : ∀ x,
      evalGate (.xorLike bias) (f x) (g x) = xor (xor (f x) (g x)) bias := by
    intro x
    rfl
  have hc := ss30_coeffs_xor_const (fun x => xor (f x) (g x)) bias
  constructor
  · calc
      pairCoeff01 (fun x => evalGate (.xorLike bias) (f x) (g x)) =
          pairCoeff01 (fun x => xor (xor (f x) (g x)) bias) :=
        pairCoeff01_congr hpoint
      _ = pairCoeff01 (fun x => xor (f x) (g x)) := hc.1
      _ = xor (pairCoeff01 f) (pairCoeff01 g) := by
        unfold pairCoeff01
        rw [topCoeff_xor]
  constructor
  · calc
      pairCoeff02 (fun x => evalGate (.xorLike bias) (f x) (g x)) =
          pairCoeff02 (fun x => xor (xor (f x) (g x)) bias) :=
        pairCoeff02_congr hpoint
      _ = pairCoeff02 (fun x => xor (f x) (g x)) := hc.2.1
      _ = xor (pairCoeff02 f) (pairCoeff02 g) := by
        unfold pairCoeff02
        rw [topCoeff_xor]
  · calc
      pairCoeff12 (fun x => evalGate (.xorLike bias) (f x) (g x)) =
          pairCoeff12 (fun x => xor (xor (f x) (g x)) bias) :=
        pairCoeff12_congr hpoint
      _ = pairCoeff12 (fun x => xor (f x) (g x)) := hc.2.2.1
      _ = xor (pairCoeff12 f) (pairCoeff12 g) := by
        unfold pairCoeff12
        rw [topCoeff_xor]

/-- XOR of two raw-AND one-gate outputs cannot contain the full quadratic
    triangle: XORing two one-edge profiles can never yield three edges. -/
theorem ss30_finalXor_two_rawAnd_tc
    {f g : (Nat → Bool) → Bool}
    (hf : SS30RawAndNormal f) (hg : SS30RawAndNormal g) (bias : Bool) :
    SS30TriangleCubic
      (fun x => evalGate (.xorLike bias) (f x) (g x)) := by
  intro h01 h02 h12
  have hF := ss30_rawAnd_qOneEdge hf
  have hG := ss30_rawAnd_qOneEdge hg
  have hc := ss30_xorLike_pair_coeffs f g bias
  rw [hc.1] at h01
  rw [hc.2.1] at h02
  rw [hc.2.2] at h12
  rcases hF with hF | hF | hF | hF <;>
  rcases hG with hG | hG | hG | hG <;>
    simp_all

/-- Gate-type count used only to transport the physical `Xcount ≤ 1`
    hypothesis into the semantic balanced branch. -/
def ss30XorBit : GateFn → Nat
  | .xorLike _ => 1
  | .andLike _ _ _ => 0

def SS30AtMostOneXor (f0 f1 f2 : GateFn) : Prop :=
  ss30XorBit f0 + ss30XorBit f1 + ss30XorBit f2 ≤ 1

/-- Independent-prefix balanced branch: two one-gate raw functions feeding
    the final gate.  At most one physical XOR gate suffices for
    triangle=>cubic. -/
theorem ss30_independent_raw_gates_tc
    (fn0 fn1 fn2 : GateFn)
    {u0 v0 u1 v1 : Wire}
    (hu0 : RawWire u0) (hv0 : RawWire v0)
    (hu1 : RawWire u1) (hv1 : RawWire v1)
    (hX : SS30AtMostOneXor fn0 fn1 fn2) :
    SS30TriangleCubic
      (fun x => evalGate fn2
        (evalGate fn0 (getWire x [] u0) (getWire x [] v0))
        (evalGate fn1 (getWire x [] u1) (getWire x [] v1))) := by
  cases fn0 with
  | xorLike b0 =>
      have h0 := ss30_raw_xor_gate_normal b0 hu0 hv0
      cases fn1 with
      | xorLike b1 =>
          cases fn2 with
          | xorLike b2 =>
              simp [SS30AtMostOneXor, ss30XorBit] at hX
          | andLike a2 b2 c2 =>
              simp [SS30AtMostOneXor, ss30XorBit] at hX
      | andLike a1 b1 c1 =>
          have h1 := ss30_raw_and_gate_normal a1 b1 c1 hu1 hv1
          cases fn2 with
          | xorLike b2 =>
              simp [SS30AtMostOneXor, ss30XorBit] at hX
          | andLike a2 b2 c2 =>
              exact ss30_finalAnd_marked_tc
                (ss30_marked_of_rawXor h0) (ss30_marked_of_rawAnd h1)
                (by rfl) a2 b2 c2
  | andLike a0 b0 c0 =>
      have h0 := ss30_raw_and_gate_normal a0 b0 c0 hu0 hv0
      cases fn1 with
      | xorLike b1 =>
          have h1 := ss30_raw_xor_gate_normal b1 hu1 hv1
          cases fn2 with
          | xorLike b2 =>
              simp [SS30AtMostOneXor, ss30XorBit] at hX
          | andLike a2 b2 c2 =>
              exact ss30_finalAnd_marked_tc
                (ss30_marked_of_rawAnd h0) (ss30_marked_of_rawXor h1)
                (by rfl) a2 b2 c2
      | andLike a1 b1 c1 =>
          have h1 := ss30_raw_and_gate_normal a1 b1 c1 hu1 hv1
          cases fn2 with
          | xorLike b2 =>
              exact ss30_finalXor_two_rawAnd_tc h0 h1 b2
          | andLike a2 b2 c2 =>
              exact ss30_finalAnd_marked_tc
                (ss30_marked_of_rawAnd h0) (ss30_marked_of_rawAnd h1)
                (by rfl) a2 b2 c2

/-- Affine post-processing of a function preserves triangle=>cubic. -/
theorem ss30_triangleCubic_unary_post
    {f : (Nat → Bool) → Bool} (hf : SS30TriangleCubic f)
    (phi : Bool → Bool) :
    SS30TriangleCubic (fun x => phi (f x)) := by
  obtain ⟨A, p, hphi⟩ := ss30_unary_bool_affine phi
  cases p
  · intro h01 h02 h12
    have hpoint : ∀ x, phi (f x) = A := by
      intro x
      rw [hphi]
      simp
    have hc : pairCoeff01 (fun _ : Nat → Bool => A) = false := by
        simp [pairCoeff01, topCoeff]
    have h01' : pairCoeff01 (fun _ : Nat → Bool => A) = true := by
      rw [← pairCoeff01_congr hpoint]
      exact h01
    exact False.elim (Bool.noConfusion (hc.symm.trans h01'))
  · intro h01 h02 h12
    have hpoint : ∀ x, phi (f x) = xor (f x) A := by
      intro x
      rw [hphi]
      cases A <;> cases f x <;> rfl
    have hc := ss30_coeffs_xor_const f A
    have h01' : pairCoeff01 f = true := by
      rw [pairCoeff01_congr hpoint, hc.1] at h01
      exact h01
    have h02' : pairCoeff02 f = true := by
      rw [pairCoeff02_congr hpoint, hc.2.1] at h02
      exact h02
    have h12' : pairCoeff12 f = true := by
      rw [pairCoeff12_congr hpoint, hc.2.2.1] at h12
      exact h12
    have hcf := hf h01' h02' h12'
    rw [cubicCoeff012_congr hpoint, hc.2.2.2]
    exact hcf

/-- Any raw one-gate function has an at-most-two-coordinate normal. -/
theorem ss30_raw_gate_pairNormal
    (fn : GateFn) {u v : Wire} (hu : RawWire u) (hv : RawWire v) :
    SS30PairNormal
      (fun x => evalGate fn (getWire x [] u) (getWire x [] v)) := by
  cases fn with
  | xorLike bias =>
      exact ss30_pairNormal_of_rawXorNormal
        (ss30_raw_xor_gate_normal bias hu hv)
  | andLike a b c =>
      exact ss30_pairNormal_of_rawAndNormal
        (ss30_raw_and_gate_normal a b c hu hv)

/-- Raw wires ignore the prior gate-value list. -/
theorem ss30_getWire_raw_prior
    {w : Wire} (hw : RawWire w)
    (x : Nat → Bool) (prior : List Bool) :
    getWire x prior w = getWire x [] w := by
  cases w with
  | inp i => rfl
  | const b => rfl
  | gate k => simp [RawWire] at hw

/-- Swap the two physical inputs of a gate, swapping the input biases of an
    AND-like gate. -/
def ss30SwapGateFn : GateFn → GateFn
  | .xorLike a => .xorLike a
  | .andLike a b c => .andLike b a c

/-- Semantic correctness of `ss30SwapGateFn`. -/
theorem ss30_evalGate_swap (fn : GateFn) (u v : Bool) :
    evalGate fn u v = evalGate (ss30SwapGateFn fn) v u := by
  cases fn with
  | xorLike a => cases a <;> cases u <;> cases v <;> rfl
  | andLike a b c =>
      cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

/-- Semantic value of gate 0 in an explicit three-gate circuit. -/
def ss30V0 (g0 : GateDef) (x : Nat → Bool) : Bool :=
  evalGate g0.fn (getWire x [] g0.lhs) (getWire x [] g0.rhs)

/-- Semantic value of gate 1. -/
def ss30V1 (g0 g1 : GateDef) (x : Nat → Bool) : Bool :=
  evalGate g1.fn
    (getWire x [ss30V0 g0 x] g1.lhs)
    (getWire x [ss30V0 g0 x] g1.rhs)

/-- Semantic value of gate 2. -/
def ss30V2 (g0 g1 g2 : GateDef) (x : Nat → Bool) : Bool :=
  evalGate g2.fn
    (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.lhs)
    (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.rhs)

/-- The explicit three-gate evaluator agrees with `circuitOutput`. -/
theorem ss30_circuitOutput_three
    (g0 g1 g2 : GateDef) (x : Nat → Bool) :
    circuitOutput [g0, g1, g2] x = ss30V2 g0 g1 g2 x := by rfl

/-- Conceptual (rather than 4-way wiring) classification of the middle gate. -/
inductive SS30MidSource (g1 : GateDef) : Prop
  | independent
      (hL : RawWire g1.lhs) (hR : RawWire g1.rhs) : SS30MidSource g1
  | unary0
      (hL : g1.lhs = .gate 0) (hR : g1.rhs = .gate 0) : SS30MidSource g1
  | extendL
      (hL : g1.lhs = .gate 0) (hR : RawWire g1.rhs) : SS30MidSource g1
  | extendR
      (hL : RawWire g1.lhs) (hR : g1.rhs = .gate 0) : SS30MidSource g1

/-- Build the conceptual middle-gate classification from WF source classes. -/
theorem ss30_midSource_of_shape
    (g1 : GateDef)
    (hL : RawWire g1.lhs ∨ g1.lhs = .gate 0)
    (hR : RawWire g1.rhs ∨ g1.rhs = .gate 0) :
    SS30MidSource g1 := by
  rcases hL with hL | hL <;> rcases hR with hR | hR
  · exact SS30MidSource.independent hL hR
  · exact SS30MidSource.extendR hL hR
  · exact SS30MidSource.extendL hL hR
  · exact SS30MidSource.unary0 hL hR

/-- Exhaustive conceptual classification of the final gate's two sources. -/
inductive SS30FinalSource (g2 : GateDef) : Prop
  | rawRaw (hL : RawWire g2.lhs) (hR : RawWire g2.rhs) : SS30FinalSource g2
  | g0RawL (hL : g2.lhs = .gate 0) (hR : RawWire g2.rhs) : SS30FinalSource g2
  | g0RawR (hL : RawWire g2.lhs) (hR : g2.rhs = .gate 0) : SS30FinalSource g2
  | g1RawL (hL : g2.lhs = .gate 1) (hR : RawWire g2.rhs) : SS30FinalSource g2
  | g1RawR (hL : RawWire g2.lhs) (hR : g2.rhs = .gate 1) : SS30FinalSource g2
  | g0g0 (hL : g2.lhs = .gate 0) (hR : g2.rhs = .gate 0) : SS30FinalSource g2
  | g1g1 (hL : g2.lhs = .gate 1) (hR : g2.rhs = .gate 1) : SS30FinalSource g2
  | g0g1 (hL : g2.lhs = .gate 0) (hR : g2.rhs = .gate 1) : SS30FinalSource g2
  | g1g0 (hL : g2.lhs = .gate 1) (hR : g2.rhs = .gate 0) : SS30FinalSource g2

/-- Build the final-source classification from `three_gate_wf_source_shape`. -/
theorem ss30_finalSource_of_shape
    (g2 : GateDef)
    (hL : RawWire g2.lhs ∨ g2.lhs = .gate 0 ∨ g2.lhs = .gate 1)
    (hR : RawWire g2.rhs ∨ g2.rhs = .gate 0 ∨ g2.rhs = .gate 1) :
    SS30FinalSource g2 := by
  rcases hL with hL | hL0 | hL1 <;>
  rcases hR with hR | hR0 | hR1
  · exact SS30FinalSource.rawRaw hL hR
  · exact SS30FinalSource.g0RawR hL hR0
  · exact SS30FinalSource.g1RawR hL hR1
  · exact SS30FinalSource.g0RawL hL0 hR
  · exact SS30FinalSource.g0g0 hL0 hR0
  · exact SS30FinalSource.g0g1 hL0 hR1
  · exact SS30FinalSource.g1RawL hL1 hR
  · exact SS30FinalSource.g1g0 hL1 hR0
  · exact SS30FinalSource.g1g1 hL1 hR1
