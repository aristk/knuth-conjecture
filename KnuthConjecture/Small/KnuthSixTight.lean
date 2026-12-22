import KnuthConjecture.Small.KnuthSixHeight
import KnuthConjecture.Small.KnuthTightPorts

set_option autoImplicit false
namespace KnuthSix
open KnuthMenu KnuthMenuLemmas KnuthShift KnuthPortChart KnuthTightPorts KnuthDeg4
open KnuthCritical KnuthCritTransfer KnuthHeightLemma L4GraphReducedMinimal
open L4R4ConeANDResidualClosed

theorem run_congr_below {n : Nat} {x y : Point} (hxy : ∀ i, i < n → x i = y i) :
    ∀ (c : Circuit) (prior : List Bool),
      (∀ gd ∈ c, (∀ i, gd.lhs = .inp i → i < n) ∧ (∀ i, gd.rhs = .inp i → i < n)) →
      runCircuitAux x prior c = runCircuitAux y prior c
  | [], _, _ => rfl
  | gd :: rest, prior, hin => by
      have hw : ∀ w : Wire, (∀ i, w = .inp i → i < n) →
          getWire x prior w = getWire y prior w := by
        intro w hw
        cases w with
        | inp i => exact hxy i (hw i rfl)
        | gate k => rfl
        | const b => rfl
      have h0 := hin gd (by simp)
      simp only [runCircuitAux]
      rw [hw _ h0.1, hw _ h0.2, run_congr_below hxy rest _
        (fun gd' hgd' => hin gd' (List.mem_cons_of_mem _ hgd'))]

theorem inputs_below {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C) :
    ∀ gd ∈ C, (∀ i, gd.lhs = .inp i → i < 6) ∧ (∀ i, gd.rhs = .inp i → i < 6) := by
  intro gd hgd
  obtain ⟨⟨p, hp⟩, rfl⟩ := List.mem_iff_get.mp hgd
  exact no_extra_input_operand_of_lengthMinimal hmin (MOD3_profile r 6 (by omega)) hp

theorem value_trunc {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    (x : Point) (k : Nat) :
    value C x (.gate k) = value C (fun i => if i < 6 then x i else false) (.gate k) := by
  show getWire x (runCircuitAux x [] C) (.gate k) =
    getWire _ (runCircuitAux (fun i => if i < 6 then x i else false) [] C) (.gate k)
  rw [run_congr_below (x := x) (y := fun i => if i < 6 then x i else false)
    (fun i hi => by simp [hi]) C [] (inputs_below hmin)]
  rfl

/-- **Affine before the first AND, everywhere.** -/
theorem affine_all {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C) {g : Nat}
    (hfirst : ∀ j, j < g → ¬ IsAnd C j) {k : Nat} (hk : k < g) (x : Point) :
    value C x (.gate k) =
      xor (dot 6 (wireMask (runMask [] C) (.gate k)) x) (value C (fun _ => false) (.gate k)) := by
  rw [value_trunc hmin x k, affine_below (w := .gate k) hmin.wf 6 hfirst hk
      (fun i hi => by simp [show ¬ i < 6 by omega]),
    dot_congr (wireMask (runMask [] C) (.gate k)) (fun i => if i < 6 then x i else false) x 6
      (fun i hi => by simp [hi])]

theorem affine_pair {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C) {g : Nat}
    (hfirst : ∀ j, j < g → ¬ IsAnd C j) {k : Nat} (hk : k < g) {a b : Nat}
    (hP : Pair 6 (wireMask (runMask [] C) (.gate k)) a b) (x : Point) :
    value C x (.gate k) = xor (xor (x a) (x b)) (value C (fun _ => false) (.gate k)) := by
  rw [affine_all hmin hfirst hk x, dot_pair_of hP x]

theorem first_operand_port {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    {g : Nat} (hgl : g < C.length) (hfirst : ∀ j, j < g → ¬ IsAnd C j) {w : Wire}
    (hw : (C.getD g GATE_DEFAULT).lhs = w ∨ (C.getD g GATE_DEFAULT).rhs = w) : IsPort C w := by
  have hnc := no_const_operand_of_lengthMinimal hmin (MOD3_profile r 6 (by omega)) hgl
  rw [← getD_ops hgl] at hnc
  have href := refOk hmin.wf hgl
  cases w with
  | inp i => exact Or.inl ⟨i, rfl⟩
  | const b =>
      exfalso
      rcases hw with h | h
      · exact hnc (Or.inl ⟨b, h⟩)
      · exact hnc (Or.inr ⟨b, h⟩)
  | gate k =>
      have hk : k < g := by
        rcases hw with h | h
        · have := href.1
          rw [h] at this
          exact this
        · have := href.2
          rw [h] at this
          exact this
      cases hf : (C.getD k GATE_DEFAULT).fn with
      | xorLike s => exact Or.inr ⟨k, s, by omega, rfl, hf⟩
      | andLike a b cc => exact absurd ⟨by omega, a, b, cc, hf⟩ (hfirst k hk)

/-- A gate before the first AND with a one-coordinate mask is degenerate. -/
theorem single_xor_false {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    {g : Nat} (hfirst : ∀ j, j < g → ¬ IsAnd C j) {k : Nat} (hk : k < g) (hkl : k < C.length)
    {a : Nat} (hS : Single 6 (wireMask (runMask [] C) (.gate k)) a) : False := by
  apply no_DegenAllX_of_lengthMinimal hmin (MOD3_profile r 6 (by omega)) hkl
  right
  refine ⟨.inp a, value C (fun _ => false) (.gate k), ?_, ?_, ?_⟩
  · intro j hj
    cases hj
  · intro h
    cases h
  · intro x
    have h := affine_all hmin hfirst hk x
    rw [dot_single_of hS x] at h
    exact h

/-- A port of the first AND with a one-coordinate mask is that primary input. -/
theorem single_port_input {r : Nat} {C : Circuit} (hmin : LengthMinimalFor (MOD 3 r 6) C)
    {g : Nat} (hfirst : ∀ j, j < g → ¬ IsAnd C j) {w : Wire} (hw : IsPort C w)
    (hwg : wireRefOk g w) {a : Nat} (hS : Single 6 (wireMask (runMask [] C) w) a) :
    w = .inp a := by
  rcases hw with ⟨i, rfl⟩ | ⟨k, s, hkl, rfl, _⟩
  · have h := hS.2 a hS.1
    simp [wireMask] at h
    subst h
    rfl
  · exact (single_xor_false hmin hfirst hwg hkl hS).elim

/-- A port with a pair mask is a XOR gate. -/
theorem pair_port_gate {C : Circuit} {w : Wire} (hw : IsPort C w) {a b : Nat}
    (hP : Pair 6 (wireMask (runMask [] C) w) a b) :
    ∃ k s, k < C.length ∧ w = .gate k ∧ (C.getD k GATE_DEFAULT).fn = .xorLike s := by
  rcases hw with ⟨i, rfl⟩ | h
  · exfalso
    obtain ⟨ha, hb, hab, hL⟩ := hP
    have h1 := hL a ha
    have h2 := hL b hb
    simp [wireMask] at h1 h2
    exact hab (h1.trans h2.symm)
  · exact h

/-- **Rewiring.** A gate equal to `x_a ⊕ x_b ⊕ s` everywhere may read `a, b` directly: the
circuit keeps its length, every value and its minimality. -/
theorem pair_rewire {f : (Nat → Bool) → Bool} {C : Circuit} (hmin : LengthMinimalFor f C)
    {k : Nat} (hkl : k < C.length) {a b : Nat} {s : Bool}
    (haff : ∀ x, value C x (.gate k) = xor (xor (x a) (x b)) s) :
    ∃ C' : Circuit, LengthMinimalFor f C' ∧ C'.length = C.length ∧
      (∀ x, runCircuitAux x [] C' = runCircuitAux x [] C) ∧
      C'.getD k GATE_DEFAULT = ⟨.xorLike s, .inp a, .inp b⟩ ∧
      ∀ q, q < C.length → q ≠ k → C'.getD q GATE_DEFAULT = C.getD q GATE_DEFAULT := by
  have hwf := hmin.wf
  have hval : ∀ x, evalGate (C.getD k GATE_DEFAULT).fn (value C x (C.getD k GATE_DEFAULT).lhs)
      (value C x (C.getD k GATE_DEFAULT).rhs) = xor (xor (x a) (x b)) s := by
    intro x
    rw [← haff x]
    exact (val_gate hwf hkl x).symm
  have hrun : ∀ x, runCircuitAux x []
      (L4R3ReplaceGateAt.replaceGateAt k ⟨.xorLike s, .inp a, .inp b⟩ C) =
        runCircuitAux x [] C := by
    intro x
    apply L4R3ReplaceGateAt.runCircuitAux_replaceGateAt x [] C k
    apply L4R3ReplaceGateAt.replacementCorrectFrom_of_computed x [] C hwf k hkl
      (⟨.xorLike s, .inp a, .inp b⟩ : GateDef) trivial trivial
    change evalGate (.xorLike s) (x a) (x b) =
      evalGate (C.getD k GATE_DEFAULT).fn (value C x (C.getD k GATE_DEFAULT).lhs)
        (value C x (C.getD k GATE_DEFAULT).rhs)
    rw [hval x]
    rfl
  refine ⟨_, lengthMinimalFor_of_same_length hmin
      (L4R3ReplaceGateAt.WF_replaceGateAt C hwf k (⟨.xorLike s, .inp a, .inp b⟩ : GateDef)
        trivial trivial)
      (fun x => by
        unfold circuitOutput
        rw [hrun x]
        exact hmin.computes x)
      (L4R3ReplaceGateAt.replaceGateAt_length C k _),
    L4R3ReplaceGateAt.replaceGateAt_length C k _, hrun, ?_, ?_⟩
  · rw [replaceGateAt_getD C k _ k hkl, ite_eq_left rfl]
  · intro q hq hne
    rw [replaceGateAt_getD C k _ q hq, ite_eq_right hne]

/-- After rewiring, the gate is a private input XOR read by `t`. -/
theorem rewired_only {r : Nat} (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {k : Nat}
    (hkl : k < C.length) {a b : Nat} {s : Bool} (ha : a < 6) (hb : b < 6) (hab : a ≠ b)
    (hk : C.getD k GATE_DEFAULT = ⟨.xorLike s, .inp a, .inp b⟩) {t : Nat} (ht : t < C.length)
    (hread : refsGateB (C.getD t GATE_DEFAULT) k = true) :
    ∀ q, q < C.length → refsGateB (C.getD q GATE_DEFAULT) k = true → q = t := by
  have hdeg := input_xor_private (by omega) hmin (six_no_menu r hδ hlen) hkl ha hb hab
    (s := s) (by rw [hk]) (Or.inl ⟨by rw [hk], by rw [hk]⟩)
  exact only_reader hdeg ht hread

/-- A first AND over a primary `a` and a gate whose mask is a pair through `a` is a triangle. -/
theorem triangle_false (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {g : Nat}
    (hgl : g < C.length) (hfirst : ∀ j, j < g → ¬ IsAnd C j) {k : Nat} (hkg : k < g)
    (hkl : k < C.length) {a d : Nat} (hP : Pair 6 (wireMask (runMask [] C) (.gate k)) a d)
    (hops : ((C.getD g GATE_DEFAULT).lhs = .gate k ∧ (C.getD g GATE_DEFAULT).rhs = .inp a) ∨
      ((C.getD g GATE_DEFAULT).lhs = .inp a ∧ (C.getD g GATE_DEFAULT).rhs = .gate k)) :
    False := by
  obtain ⟨C', hmin', hlen', _, hk', hother⟩ := pair_rewire hmin hkl (affine_pair hmin hfirst hkg hP)
  have hg' : C'.getD g GATE_DEFAULT = C.getD g GATE_DEFAULT := hother g hgl (by omega)
  have hread : refsGateB (C'.getD g GATE_DEFAULT) k = true := by
    rw [hg']
    rcases hops with ⟨h, _⟩ | ⟨_, h⟩
    · exact KnuthCritical.refsGateB_of_lhs h
    · exact KnuthCritical.refsGateB_of_rhs h
  exact triangle_impossible hmin' (by omega) hkg
    (rewired_only hδ hmin' (by omega) (by omega) hP.1 hP.2.1 hP.2.2.1 hk' (by omega) hread)
    (y := .inp a) (z := .inp d) (by rw [hg']; exact hops) (Or.inl ⟨by rw [hk'], by rw [hk']⟩)

/-- Two pair masks through one coordinate under the first AND are an intersecting pair. -/
theorem double_pair_false (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) {g : Nat}
    (hgl : g < C.length) (hfirst : ∀ j, j < g → ¬ IsAnd C j) {α β γ : Bool}
    (hfg : (C.getD g GATE_DEFAULT).fn = .andLike α β γ) {kY kZ : Nat}
    (hY : (C.getD g GATE_DEFAULT).lhs = .gate kY) (hZ : (C.getD g GATE_DEFAULT).rhs = .gate kZ)
    (hkYg : kY < g) (hkZg : kZ < g) {a b d : Nat} (had : a ≠ d)
    (hPY : Pair 6 (wireMask (runMask [] C) (.gate kY)) a b)
    (hPZ : Pair 6 (wireMask (runMask [] C) (.gate kZ)) b d) : False := by
  have hYZ : kY ≠ kZ := by
    intro h
    apply no_duplicate_operand_of_lengthMinimal hmin (MOD3_profile r 6 (by omega)) hgl
    rw [← getD_ops hgl, hY, hZ, h]
  obtain ⟨C1, hmin1, hlen1, hrun1, hk1, hother1⟩ :=
    pair_rewire hmin (by omega) (affine_pair hmin hfirst hkYg hPY)
  have haffZ : ∀ x, value C1 x (.gate kZ) =
      xor (xor (x b) (x d)) (value C (fun _ => false) (.gate kZ)) := by
    intro x
    show getWire x (runCircuitAux x [] C1) (.gate kZ) = _
    rw [hrun1 x]
    exact affine_pair hmin hfirst hkZg hPZ x
  obtain ⟨C2, hmin2, hlen2, _, hk2, hother2⟩ := pair_rewire hmin1 (by omega) haffZ
  have hkY2 : C2.getD kY GATE_DEFAULT =
      ⟨.xorLike (value C (fun _ => false) (.gate kY)), .inp a, .inp b⟩ := by
    rw [hother2 kY (by omega) hYZ, hk1]
  have hg2 : C2.getD g GATE_DEFAULT = C.getD g GATE_DEFAULT := by
    rw [hother2 g (by omega) (by omega), hother1 g hgl (by omega)]
  have hreadY : refsGateB (C2.getD g GATE_DEFAULT) kY = true := by
    rw [hg2]
    exact KnuthCritical.refsGateB_of_lhs hY
  have hreadZ : refsGateB (C2.getD g GATE_DEFAULT) kZ = true := by
    rw [hg2]
    exact KnuthCritical.refsGateB_of_rhs hZ
  have hcfg : XorPairUnderAnd C2 kY kZ g :=
    ⟨by omega, by omega, by omega, ⟨_, by rw [hkY2]⟩, ⟨_, by rw [hk2]⟩,
      ⟨α, β, γ, by rw [hg2]; exact hfg⟩, Or.inl ⟨by rw [hg2]; exact hY, by rw [hg2]; exact hZ⟩,
      rewired_only hδ hmin2 (by omega) (by omega) hPY.1 hPY.2.1 hPY.2.2.1 hkY2 (by omega) hreadY,
      rewired_only hδ hmin2 (by omega) (by omega) hPZ.1 hPZ.2.1 hPZ.2.2.1 hk2 (by omega) hreadZ⟩
  exact no_intersecting_pair r hδ hmin2 (by omega) hcfg
    (Or.inr ⟨by rw [hkY2], by rw [hkY2]⟩) (Or.inl ⟨by rw [hk2], by rw [hk2]⟩)
    hPY.2.1 hPY.1 hPZ.2.1 (Ne.symm hPY.2.2.1) hPZ.2.2.1 had

/-- **R10 at six inputs.** In a twelve-gate counterexample with at most five ANDs and a covering
list of six ports, the first AND reads two primary inputs. -/
theorem first_and_inputs (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12) (hA : Acount C ≤ 5)
    {ports : List Wire} (hsize : ports.length = 6) (hnd : ports.Nodup)
    (hcover : Covers C ports) (hports : ∀ w ∈ ports, IsPort C w)
    {g : Nat} (hg : IsAnd C g) (hfirst : ∀ j, j < g → ¬ IsAnd C j) :
    ∃ i j, (C.getD g GATE_DEFAULT).lhs = .inp i ∧ (C.getD g GATE_DEFAULT).rhs = .inp j := by
  have hwf := hmin.wf
  have hC12 := six_length_eq r hδ hmin hlen
  obtain ⟨hgl, α, β, γ, hfg⟩ := hg
  have hYp := first_operand_port hmin hgl hfirst (Or.inl rfl)
  have hZp := first_operand_port hmin hgl hfirst (Or.inr rfl)
  have href := refOk hwf hgl
  rcases first_and_config 6 r (Nat.le_refl 6) hδ hwf (by omega) hmin.computes hsize hnd hcover
      hports (by omega) ⟨hgl, α, β, γ, hfg⟩ hfirst hYp hZp with
    ⟨a, d, _, hSY, hSZ⟩ | ⟨a, d, hSY, hPZ⟩ | ⟨a, d, hPY, hSZ⟩ | ⟨a, b, d, had, hPY, hPZ⟩
  · exact ⟨a, d, single_port_input hmin hfirst hYp href.1 hSY,
      single_port_input hmin hfirst hZp href.2 hSZ⟩
  · exfalso
    have hY := single_port_input hmin hfirst hYp href.1 hSY
    obtain ⟨k, _, hkl, hZk, _⟩ := pair_port_gate hZp hPZ
    have hkg : k < g := by
      have := href.2
      rw [hZk] at this
      exact this
    rw [hZk] at hPZ
    exact triangle_false r hδ hmin hlen hgl hfirst hkg hkl hPZ (Or.inr ⟨hY, hZk⟩)
  · exfalso
    have hZ := single_port_input hmin hfirst hZp href.2 hSZ
    obtain ⟨k, _, hkl, hYk, _⟩ := pair_port_gate hYp hPY
    have hkg : k < g := by
      have := href.1
      rw [hYk] at this
      exact this
    rw [hYk] at hPY
    exact triangle_false r hδ hmin hlen hgl hfirst hkg hkl hPY (Or.inl ⟨hYk, hZ⟩)
  · exfalso
    obtain ⟨kY, _, _, hYk, _⟩ := pair_port_gate hYp hPY
    obtain ⟨kZ, _, _, hZk, _⟩ := pair_port_gate hZp hPZ
    have hkYg : kY < g := by
      have := href.1
      rw [hYk] at this
      exact this
    have hkZg : kZ < g := by
      have := href.2
      rw [hZk] at this
      exact this
    rw [hYk] at hPY
    rw [hZk] at hPZ
    exact double_pair_false r hδ hmin hlen hgl hfirst hfg hYk hZk hkYg hkZg had hPY hPZ

theorem index_of_mem {C : Circuit} {gd : GateDef} (h : gd ∈ C) :
    ∃ g, g < C.length ∧ C.getD g GATE_DEFAULT = gd := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, hi]⟩

theorem exists_first_and {C : Circuit} (h : 0 < Acount C) :
    ∃ g, IsAnd C g ∧ ∀ j, j < g → ¬ IsAnd C j := by
  obtain ⟨g0, hg0⟩ : ∃ g, IsAnd C g := by
    rw [acount_eq] at h
    obtain ⟨gd, hgd⟩ := List.exists_mem_of_length_pos h
    obtain ⟨hmem, hand⟩ := List.mem_filter.mp hgd
    obtain ⟨i, hi, hget⟩ := index_of_mem hmem
    refine ⟨i, hi, ?_⟩
    rw [hget]
    unfold isAndB at hand
    cases hf : gd.fn with
    | xorLike s => simp [hf] at hand
    | andLike a b cc => exact ⟨a, b, cc, rfl⟩
  induction g0 using Nat.strongRecOn with
  | _ n ih =>
    by_cases hm : ∃ m, m < n ∧ IsAnd C m
    · obtain ⟨m, hmn, hmA⟩ := hm
      exact ih m hmn hmA
    · exact ⟨n, hg0, fun m hmn hmA => hm ⟨m, hmn, hmA⟩⟩

theorem xor_of_mem_xorPositions {C : Circuit} {k : Nat}
    (h : k ∈ L4R9ListCore.xorPositions C) :
    k < C.length ∧ ∃ s, (C.getD k GATE_DEFAULT).fn = .xorLike s := by
  unfold L4R9ListCore.xorPositions at h
  obtain ⟨hk, hx⟩ := List.mem_filter.mp h
  refine ⟨List.mem_range.mp hk, ?_⟩
  unfold L4Parity.isXorGateB at hx
  cases hf : (C.getD k GATE_DEFAULT).fn with
  | xorLike s => exact ⟨s, rfl⟩
  | andLike a b cc =>
      rw [hf] at hx
      exact absurd hx (by simp)

theorem branch_II (r : Nat) (hδ : (6 + r) % 3 ≠ 0) {C : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 6) C) (hlen : C.length ≤ 12)
    (hnoinp : ∀ g, g < C.length → ∀ (a b cc : Bool) (i : Nat),
      (C.getD g GATE_DEFAULT).fn = .andLike a b cc →
      ((C.getD g GATE_DEFAULT).lhs = .inp i ∨ (C.getD g GATE_DEFAULT).rhs = .inp i) → False) :
    False := by
  have hwf := hmin.wf
  have hK : knuthK 6 r = 13 := by simp [knuthK, knuthDelta, hδ]
  have hst := KnuthGeneral.counterexample_structure_ih (n := 6) (r := r) (by omega) (by omega)
    KnuthGeneral.kBelow_six hmin (by omega)
  have hC12 : C.length = 12 := hst.1
  have hA5 : 5 ≤ Acount C := hst.2.2.1
  have hX7 : Xcount C ≤ 7 := hst.2.2.2.1
  have hXA := Xcount_Acount_length C
  by_cases hall : ∀ q, q < C.length → (∃ s, (C.getD q GATE_DEFAULT).fn = .xorLike s) →
      ∃ h, IsAnd C h ∧ refsGateB (C.getD h GATE_DEFAULT) q = true
  · -- Every XOR is read by an AND: no private chain or pair, so the height lemma applies.
    apply height_lemma r hδ hmin hlen
      (fun g hg a b cc i _ hf hl _ => hnoinp g hg a b cc i hf (Or.inl hl))
    · rintro q p a b c ⟨hq, hp, ⟨s, hfq⟩, _, _, ⟨s', hfp⟩, _, honly⟩
      obtain ⟨h, ⟨hhl, α, β, γ, hfh⟩, hread⟩ := hall q hq ⟨s, hfq⟩
      have hhp := honly h hhl hread
      subst hhp
      rw [hfh] at hfp
      cases hfp
    · rintro p q q' a b c d ⟨hp, ⟨s, hfp⟩, hlp, _, ⟨sq, hfq⟩, _, honly, _⟩ _ _
      have hq : q < C.length := by
        have := (refOk hwf hp).1
        rw [hlp] at this
        change q < p at this
        omega
      obtain ⟨h, ⟨hhl, α, β, γ, hfh⟩, hread⟩ := hall q hq ⟨sq, hfq⟩
      have hhp := honly h hhl hread
      subst hhp
      rw [hfh] at hfp
      cases hfp
  · -- Some XOR `q0` has no AND reader: the other XORs cover every AND operand.
    obtain ⟨q0, hq0, hx0, hnr⟩ : ∃ q0, q0 < C.length ∧
        (∃ s, (C.getD q0 GATE_DEFAULT).fn = .xorLike s) ∧
        ∀ h, IsAnd C h → refsGateB (C.getD h GATE_DEFAULT) q0 = false := by
      apply Classical.byContradiction
      intro hcon
      apply hall
      intro q hq hx
      apply Classical.byContradiction
      intro hnone
      apply hcon
      refine ⟨q, hq, hx, fun h hh => ?_⟩
      cases hr : refsGateB (C.getD h GATE_DEFAULT) q with
      | false => rfl
      | true => exact absurd ⟨h, hh, hr⟩ hnone
    obtain ⟨s0, hs0⟩ := hx0
    have hq0mem : q0 ∈ L4R9ListCore.xorPositions C := L4R9ListCore.mem_xorPositions C hq0 hs0
    have hxnd : (L4R9ListCore.xorPositions C).Nodup := by
      unfold L4R9ListCore.xorPositions
      exact List.nodup_range.sublist List.filter_sublist
    have hcover : Covers C (((L4R9ListCore.xorPositions C).erase q0).map Wire.gate) := by
      intro gd hgd a b cc hfn w harg hp
      obtain ⟨g, hg, hget⟩ := index_of_mem hgd
      rw [← hget] at hfn harg
      rcases hp with ⟨i, rfl⟩ | ⟨k, s, hk, rfl, hfk⟩
      · exact (hnoinp g hg a b cc i hfn harg).elim
      · have hne : k ≠ q0 := by
          intro hkq
          subst hkq
          have hr : refsGateB (C.getD g GATE_DEFAULT) k = true := by
            rcases harg with h | h
            · exact KnuthCritical.refsGateB_of_lhs h
            · exact KnuthCritical.refsGateB_of_rhs h
          rw [hnr g ⟨hg, a, b, cc, hfn⟩] at hr
          cases hr
        exact List.mem_map.mpr ⟨k, (List.mem_erase_of_ne hne).2
          (L4R9ListCore.mem_xorPositions C hk hfk), rfl⟩
    have hlen6 : (((L4R9ListCore.xorPositions C).erase q0).map Wire.gate).length =
        Xcount C - 1 := by
      rw [List.length_map, List.length_erase_of_mem hq0mem, L4R9ListCore.xorPositions_length]
    have hrank := ports_rank 6 r (by omega) hδ C hwf (by omega) hmin.computes _ hcover
    obtain ⟨g, hg, hfirst⟩ := exists_first_and (C := C) (by omega)
    obtain ⟨i, _, hi, _⟩ := first_and_inputs r hδ hmin hlen (by omega) (by omega)
      (nodup_map_on _ (hxnd.erase q0) Wire.gate (fun _ _ _ _ h => Wire.gate.inj h)) hcover
      (fun w hw => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
        obtain ⟨hkl, s, hf⟩ := xor_of_mem_xorPositions (List.mem_of_mem_erase hk)
        exact Or.inr ⟨k, s, hkl, rfl, hf⟩) hg hfirst
    obtain ⟨hgl, a, b, cc, hfg⟩ := hg
    exact hnoinp g hgl a b cc i hfg (Or.inl hi)

end KnuthSix
