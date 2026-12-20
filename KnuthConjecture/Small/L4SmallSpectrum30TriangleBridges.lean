import KnuthConjecture.Small.L4SmallSpectrum30TriangleRound4
import KnuthConjecture.Small.L4Structural

set_option autoImplicit false

/-- Translate the physical count of XOR gates into the Round4 gate-kind count. -/
theorem ss30_xcount_three_to_atMostOne
    (g0 g1 g2 : GateDef)
    (hX : Xcount [g0, g1, g2] ≤ 1) :
    SS30AtMostOneXor g0.fn g1.fn g2.fn := by
  cases g0 with
  | mk f0 l0 r0 =>
    cases g1 with
    | mk f1 l1 r1 =>
      cases g2 with
      | mk f2 l2 r2 =>
        cases f0 <;> cases f1 <;> cases f2 <;>
          simp_all [Xcount, SS30AtMostOneXor, ss30XorBit]

private theorem ss30_tc_of_pointwise
    {f g : (Nat → Bool) → Bool}
    (h : ∀ x, f x = g x)
    (hg : SS30TriangleCubic g) : SS30TriangleCubic f :=
  ss30_triangleCubic_congr_on3 (by intro x _; exact h x) hg

private theorem ss30_pair_tc
    {f : (Nat → Bool) → Bool} (hf : SS30PairNormal f) :
    SS30TriangleCubic f := by
  intro h01 h02 h12
  exact False.elim (ss30_pairNormal_not_full_triangle hf
    ⟨h01, h02, h12⟩)

private theorem ss30_v0_pair
    (g0 : GateDef) (h0L : RawWire g0.lhs) (h0R : RawWire g0.rhs) :
    SS30PairNormal (ss30V0 g0) := by
  exact ss30_raw_gate_pairNormal g0.fn h0L h0R

private theorem ss30_v1_independent_eq
    (g0 g1 : GateDef)
    (hL : RawWire g1.lhs) (hR : RawWire g1.rhs)
    (x : Nat → Bool) :
    ss30V1 g0 g1 x =
      evalGate g1.fn (getWire x [] g1.lhs) (getWire x [] g1.rhs) := by
  change evalGate g1.fn
    (getWire x [ss30V0 g0 x] g1.lhs)
    (getWire x [ss30V0 g0 x] g1.rhs) = _
  rw [ss30_getWire_raw_prior hL x [ss30V0 g0 x],
      ss30_getWire_raw_prior hR x [ss30V0 g0 x]]

private theorem ss30_v1_unary_eq
    (g0 g1 : GateDef)
    (hL : g1.lhs = .gate 0) (hR : g1.rhs = .gate 0)
    (x : Nat → Bool) :
    ss30V1 g0 g1 x =
      evalGate g1.fn (ss30V0 g0 x) (ss30V0 g0 x) := by
  simp [ss30V1, hL, hR, getWire]

private theorem ss30_v1_extendL_eq
    (g0 g1 : GateDef)
    (hL : g1.lhs = .gate 0) (hR : RawWire g1.rhs)
    (x : Nat → Bool) :
    ss30V1 g0 g1 x =
      evalGate g1.fn (ss30V0 g0 x) (getWire x [] g1.rhs) := by
  change evalGate g1.fn
    (getWire x [ss30V0 g0 x] g1.lhs)
    (getWire x [ss30V0 g0 x] g1.rhs) = _
  rw [hL, ss30_getWire_raw_prior hR x [ss30V0 g0 x]]
  rfl

private theorem ss30_v1_extendR_eq
    (g0 g1 : GateDef)
    (hL : RawWire g1.lhs) (hR : g1.rhs = .gate 0)
    (x : Nat → Bool) :
    ss30V1 g0 g1 x =
      evalGate g1.fn (getWire x [] g1.lhs) (ss30V0 g0 x) := by
  change evalGate g1.fn
    (getWire x [ss30V0 g0 x] g1.lhs)
    (getWire x [ss30V0 g0 x] g1.rhs) = _
  rw [hR, ss30_getWire_raw_prior hL x [ss30V0 g0 x]]
  rfl

/-- Every well-formed middle gate, including a dead or independent one,
    has the triangle=>cubic property before it reaches gate 2. -/
theorem ss30_v1_triangleCubic
    (g0 g1 : GateDef)
    (h0L : RawWire g0.lhs) (h0R : RawWire g0.rhs)
    (hmid : SS30MidSource g1) :
    SS30TriangleCubic (ss30V1 g0 g1) := by
  have h0 : SS30PairNormal (ss30V0 g0) :=
    ss30_v0_pair g0 h0L h0R
  cases hmid with
  | independent hL hR =>
      exact ss30_tc_of_pointwise
        (ss30_v1_independent_eq g0 g1 hL hR)
        (ss30_pair_tc (ss30_raw_gate_pairNormal g1.fn hL hR))
  | unary0 hL hR =>
      exact ss30_tc_of_pointwise
        (ss30_v1_unary_eq g0 g1 hL hR)
        (ss30_triangleCubic_unary_post (ss30_pair_tc h0)
          (fun u => evalGate g1.fn u u))
  | extendL hL hR =>
      exact ss30_tc_of_pointwise
        (ss30_v1_extendL_eq g0 g1 hL hR)
        (ss30_pairNormal_post_atom_tc h0
          (ss30_rawWire_atomNormal hR)
          (fun u v => evalGate g1.fn u v))
  | extendR hL hR =>
      exact ss30_tc_of_pointwise
        (ss30_v1_extendR_eq g0 g1 hL hR)
        (ss30_pairNormal_post_atom_tc h0
          (ss30_rawWire_atomNormal hL)
          (fun u v => evalGate g1.fn v u))

/-- Final gate consumes middle gate and one raw wire; in the nonindependent
    cases the already-proved serial chain lemma handles the possible repeat. -/
theorem ss30_v1_post_raw_triangleCubic
    (g0 g1 : GateDef) (fn2 : GateFn) (w : Wire)
    (h0L : RawWire g0.lhs) (h0R : RawWire g0.rhs)
    (hmid : SS30MidSource g1) (hw : RawWire w) :
    SS30TriangleCubic
      (fun x => evalGate fn2 (ss30V1 g0 g1 x) (getWire x [] w)) := by
  have h0 : SS30PairNormal (ss30V0 g0) :=
    ss30_v0_pair g0 h0L h0R
  have hwN := ss30_rawWire_atomNormal hw
  cases hmid with
  | independent hL hR =>
      have h1 := ss30_raw_gate_pairNormal g1.fn hL hR
      exact ss30_tc_of_pointwise
        (fun x => congrArg (fun z => evalGate fn2 z (getWire x [] w))
          (ss30_v1_independent_eq g0 g1 hL hR x))
        (ss30_pairNormal_post_atom_tc h1 hwN
          (fun u v => evalGate fn2 u v))
  | unary0 hL hR =>
      exact ss30_tc_of_pointwise
        (fun x => congrArg (fun z => evalGate fn2 z (getWire x [] w))
          (ss30_v1_unary_eq g0 g1 hL hR x))
        (ss30_pairNormal_post_atom_tc h0 hwN
          (fun u v => evalGate fn2 (evalGate g1.fn u u) v))
  | extendL hL hR =>
      exact ss30_tc_of_pointwise
        (fun x => congrArg (fun z => evalGate fn2 z (getWire x [] w))
          (ss30_v1_extendL_eq g0 g1 hL hR x))
        (ss30_chain_pairNormal_atoms_tc h0
          (ss30_rawWire_atomNormal hR) hwN g1.fn fn2)
  | extendR hL hR =>
      have hchange : ∀ x,
          ss30V1 g0 g1 x =
            evalGate (ss30SwapGateFn g1.fn)
              (ss30V0 g0 x) (getWire x [] g1.lhs) := by
        intro x
        rw [ss30_v1_extendR_eq g0 g1 hL hR x,
          ss30_evalGate_swap]
      exact ss30_tc_of_pointwise
        (fun x => congrArg (fun z => evalGate fn2 z (getWire x [] w))
          (hchange x))
        (ss30_chain_pairNormal_atoms_tc h0
          (ss30_rawWire_atomNormal hL) hwN
          (ss30SwapGateFn g1.fn) fn2)

/-- All three middle-source forms are covered when the final gate reads
    gate 0 and gate 1 (a diamond, a serial extension, or a unary middle). -/
theorem ss30_v0_v1_post_triangleCubic
    (g0 g1 : GateDef) (fn2 : GateFn)
    (h0L : RawWire g0.lhs) (h0R : RawWire g0.rhs)
    (hmid : SS30MidSource g1)
    (hX : SS30AtMostOneXor g0.fn g1.fn fn2) :
    SS30TriangleCubic
      (fun x => evalGate fn2 (ss30V0 g0 x) (ss30V1 g0 g1 x)) := by
  have h0 : SS30PairNormal (ss30V0 g0) :=
    ss30_v0_pair g0 h0L h0R
  cases hmid with
  | independent hL hR =>
      exact ss30_tc_of_pointwise
        (fun x => by
          rw [ss30_v1_independent_eq g0 g1 hL hR x]
          rfl)
        (ss30_independent_raw_gates_tc g0.fn g1.fn fn2
          h0L h0R hL hR hX)
  | unary0 hL hR =>
      exact ss30_tc_of_pointwise
        (fun x => by rw [ss30_v1_unary_eq g0 g1 hL hR x])
        (ss30_triangleCubic_unary_post (ss30_pair_tc h0)
          (fun u => evalGate fn2 u (evalGate g1.fn u u)))
  | extendL hL hR =>
      exact ss30_tc_of_pointwise
        (fun x => by rw [ss30_v1_extendL_eq g0 g1 hL hR x])
        (ss30_pairNormal_post_atom_tc h0
          (ss30_rawWire_atomNormal hR)
          (fun u v => evalGate fn2 u (evalGate g1.fn u v)))
  | extendR hL hR =>
      exact ss30_tc_of_pointwise
        (fun x => by rw [ss30_v1_extendR_eq g0 g1 hL hR x])
        (ss30_pairNormal_post_atom_tc h0
          (ss30_rawWire_atomNormal hL)
          (fun u v => evalGate fn2 u (evalGate g1.fn v u)))

private theorem ss30_xorBit_swap (fn : GateFn) :
    ss30XorBit (ss30SwapGateFn fn) = ss30XorBit fn := by
  cases fn <;> rfl

/-- Second bridge: the nine semantic source classes of gate 2, with all
    four semantic source classes of gate 1 handled where they matter. -/
theorem ss30_v2_triangleCubic
    (g0 g1 g2 : GateDef)
    (h0L : RawWire g0.lhs) (h0R : RawWire g0.rhs)
    (hmid : SS30MidSource g1)
    (hfinal : SS30FinalSource g2)
    (hX : SS30AtMostOneXor g0.fn g1.fn g2.fn) :
    SS30TriangleCubic (ss30V2 g0 g1 g2) := by
  have h0 : SS30PairNormal (ss30V0 g0) :=
    ss30_v0_pair g0 h0L h0R
  cases hfinal with
  | rawRaw hL hR =>
      have heq : ∀ x : Nat → Bool,
          ss30V2 g0 g1 g2 x =
            evalGate g2.fn (getWire x [] g2.lhs) (getWire x [] g2.rhs) := by
        intro x
        change evalGate g2.fn
          (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.lhs)
          (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.rhs) = _
        rw [ss30_getWire_raw_prior hL x [ss30V0 g0 x, ss30V1 g0 g1 x],
            ss30_getWire_raw_prior hR x [ss30V0 g0 x, ss30V1 g0 g1 x]]
      exact ss30_tc_of_pointwise heq
        (ss30_pair_tc (ss30_raw_gate_pairNormal g2.fn hL hR))
  | g0RawL hL hR =>
      have heq : ∀ x : Nat → Bool,
          ss30V2 g0 g1 g2 x =
            evalGate g2.fn (ss30V0 g0 x) (getWire x [] g2.rhs) := by
        intro x
        change evalGate g2.fn
          (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.lhs)
          (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.rhs) = _
        rw [hL, ss30_getWire_raw_prior hR x [ss30V0 g0 x, ss30V1 g0 g1 x]]
        rfl
      exact ss30_tc_of_pointwise heq
        (ss30_pairNormal_post_atom_tc h0
          (ss30_rawWire_atomNormal hR)
          (fun u v => evalGate g2.fn u v))
  | g0RawR hL hR =>
      have heq : ∀ x : Nat → Bool,
          ss30V2 g0 g1 g2 x =
            evalGate g2.fn (getWire x [] g2.lhs) (ss30V0 g0 x) := by
        intro x
        change evalGate g2.fn
          (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.lhs)
          (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.rhs) = _
        rw [hR, ss30_getWire_raw_prior hL x [ss30V0 g0 x, ss30V1 g0 g1 x]]
        rfl
      exact ss30_tc_of_pointwise heq
        (ss30_pairNormal_post_atom_tc h0
          (ss30_rawWire_atomNormal hL)
          (fun u v => evalGate g2.fn v u))
  | g1RawL hL hR =>
      have heq : ∀ x : Nat → Bool,
          ss30V2 g0 g1 g2 x =
            evalGate g2.fn (ss30V1 g0 g1 x) (getWire x [] g2.rhs) := by
        intro x
        change evalGate g2.fn
          (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.lhs)
          (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.rhs) = _
        rw [hL, ss30_getWire_raw_prior hR x [ss30V0 g0 x, ss30V1 g0 g1 x]]
        rfl
      exact ss30_tc_of_pointwise heq
        (ss30_v1_post_raw_triangleCubic g0 g1 g2.fn g2.rhs
          h0L h0R hmid hR)
  | g1RawR hL hR =>
      have heq : ∀ x : Nat → Bool,
          ss30V2 g0 g1 g2 x =
            evalGate (ss30SwapGateFn g2.fn)
              (ss30V1 g0 g1 x) (getWire x [] g2.lhs) := by
        intro x
        calc
          ss30V2 g0 g1 g2 x =
              evalGate g2.fn (getWire x [] g2.lhs)
                (ss30V1 g0 g1 x) := by
              change evalGate g2.fn
                (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.lhs)
                (getWire x [ss30V0 g0 x, ss30V1 g0 g1 x] g2.rhs) = _
              rw [hR, ss30_getWire_raw_prior hL x [ss30V0 g0 x, ss30V1 g0 g1 x]]
              rfl
          _ = _ := ss30_evalGate_swap g2.fn _ _
      exact ss30_tc_of_pointwise heq
        (ss30_v1_post_raw_triangleCubic g0 g1
          (ss30SwapGateFn g2.fn) g2.lhs h0L h0R hmid hL)
  | g0g0 hL hR =>
      have heq : ∀ x : Nat → Bool,
          ss30V2 g0 g1 g2 x =
            evalGate g2.fn (ss30V0 g0 x) (ss30V0 g0 x) := by
        intro x
        simp [ss30V2, hL, hR, getWire]
      exact ss30_tc_of_pointwise heq
        (ss30_triangleCubic_unary_post (ss30_pair_tc h0)
          (fun u => evalGate g2.fn u u))
  | g1g1 hL hR =>
      have heq : ∀ x : Nat → Bool,
          ss30V2 g0 g1 g2 x =
            evalGate g2.fn (ss30V1 g0 g1 x) (ss30V1 g0 g1 x) := by
        intro x
        simp [ss30V2, hL, hR, getWire]
      exact ss30_tc_of_pointwise heq
        (ss30_triangleCubic_unary_post
          (ss30_v1_triangleCubic g0 g1 h0L h0R hmid)
          (fun u => evalGate g2.fn u u))
  | g0g1 hL hR =>
      have heq : ∀ x : Nat → Bool,
          ss30V2 g0 g1 g2 x =
            evalGate g2.fn (ss30V0 g0 x) (ss30V1 g0 g1 x) := by
        intro x
        simp [ss30V2, hL, hR, getWire]
      exact ss30_tc_of_pointwise heq
        (ss30_v0_v1_post_triangleCubic g0 g1 g2.fn
          h0L h0R hmid hX)
  | g1g0 hL hR =>
      have heq : ∀ x : Nat → Bool,
          ss30V2 g0 g1 g2 x =
            evalGate (ss30SwapGateFn g2.fn)
              (ss30V0 g0 x) (ss30V1 g0 g1 x) := by
        intro x
        calc
          ss30V2 g0 g1 g2 x =
              evalGate g2.fn (ss30V1 g0 g1 x)
                (ss30V0 g0 x) := by
              simp [ss30V2, hL, hR, getWire]
          _ = _ := ss30_evalGate_swap g2.fn _ _
      have hXswap :
          SS30AtMostOneXor g0.fn g1.fn (ss30SwapGateFn g2.fn) := by
        unfold SS30AtMostOneXor at hX ⊢
        rw [ss30_xorBit_swap]
        exact hX
      exact ss30_tc_of_pointwise heq
        (ss30_v0_v1_post_triangleCubic g0 g1
          (ss30SwapGateFn g2.fn) h0L h0R hmid hXswap)

/-- The requested capstone follows from the two bridges and the certified
    three-gate well-formed source classification. -/
theorem three_gate_one_xor_triangle_forces_cubic
    (d : Circuit)
    (hwf : WFFrom 0 d)
    (hlen : d.length = 3)
    (hX : Xcount d ≤ 1)
    (h01 : pairCoeff01 (circuitOutput d) = true)
    (h02 : pairCoeff02 (circuitOutput d) = true)
    (h12 : pairCoeff12 (circuitOutput d) = true) :
    cubicCoeff012 (circuitOutput d) = true := by
  obtain ⟨g0, g1, g2, hd, h0L, h0R, h1L, h1R, h2L, h2R⟩ :=
    three_gate_wf_source_shape d hwf hlen
  have hX3 : Xcount [g0, g1, g2] ≤ 1 := by
    rw [hd] at hX
    exact hX
  have hkind : SS30AtMostOneXor g0.fn g1.fn g2.fn :=
    ss30_xcount_three_to_atMostOne g0 g1 g2 hX3
  have hmid : SS30MidSource g1 :=
    ss30_midSource_of_shape g1 h1L h1R
  have hfinal : SS30FinalSource g2 :=
    ss30_finalSource_of_shape g2 h2L h2R
  have hsem : ∀ x : Nat → Bool,
      circuitOutput d x = ss30V2 g0 g1 g2 x := by
    intro x
    rw [hd]
    exact ss30_circuitOutput_three g0 g1 g2 x
  have htc : SS30TriangleCubic (circuitOutput d) :=
    ss30_tc_of_pointwise hsem
      (ss30_v2_triangleCubic g0 g1 g2 h0L h0R hmid hfinal hkind)
  exact htc h01 h02 h12

/-- The completed `n = 3, r = 0` small-spectrum entry. -/
theorem smallSpectrum30 : L4Structural.SmallSpectrum30 := by
  intro d hwf hcomp hlen
  have hle : Xcount d ≤ 2 :=
    mod30_3_xcount_le_two d hwf hcomp hlen
  have hge : 2 ≤ Xcount d :=
    xcount_ge_two_of_triangle_lemma d hcomp (by
      intro hX h01 h02 h12
      exact three_gate_one_xor_triangle_forces_cubic
        d hwf hlen hX h01 h02 h12)
  omega
