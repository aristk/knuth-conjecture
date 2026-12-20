import KnuthConjecture.Small.L4R4BranchCofactorCore
import KnuthConjecture.Small.L4R4OtherOperandDegenerate
import KnuthConjecture.Small.L4R4PrivateBranching

set_option autoImplicit false
namespace L4Parity
open L4Canonical
open L4GraphReducedMinimal
open L4R3ReplaceGateAt
open R1Star
open CircuitTwoBadBridge

theorem synDepends_gate_has_input_reader
    (c : Circuit) (hwf : WF c) {i : Nat} {w : Wire}
    (hdep : SynDepends c i w) :
    ∀ {p : Nat}, w = Wire.gate p → p < c.length →
      ∃ q : Nat, q ≤ p ∧ gateReads c q (Wire.inp i) := by
  induction hdep with
  | inp =>
      intro p hwire hp
      cases hwire
  | gate_l p hsub ih =>
      intro q hpq hq
      have hpq' : p = q := by
        cases hpq
        rfl
      subst q
      cases hsrc : (c.getD p GATE_DEFAULT).lhs with
      | inp t =>
          have hsub' : SynDepends c i (Wire.inp t) := by
            simpa only [hsrc] using hsub
          cases hsub'
          exact ⟨p, Nat.le_refl _, Or.inl hsrc⟩
      | gate t =>
          have hlt : t < p := lt_of_gateReads_gate c hwf hq (Or.inl hsrc)
          obtain ⟨r, hr, hread⟩ := ih hsrc (by omega)
          exact ⟨r, Nat.le_trans hr (Nat.le_of_lt hlt), hread⟩
      | const b =>
          have hsub' : SynDepends c i (Wire.const b) := by
            simpa only [hsrc] using hsub
          cases hsub'

  | gate_r p hsub ih =>
      intro q hpq hq
      have hpq' : p = q := by
        cases hpq
        rfl
      subst q
      cases hsrc : (c.getD p GATE_DEFAULT).rhs with
      | inp t =>
          have hsub' : SynDepends c i (Wire.inp t) := by
            simpa only [hsrc] using hsub
          cases hsub'
          exact ⟨p, Nat.le_refl _, Or.inr hsrc⟩
      | gate t =>
          have hlt : t < p := lt_of_gateReads_gate c hwf hq (Or.inr hsrc)
          obtain ⟨r, hr, hread⟩ := ih hsrc (by omega)
          exact ⟨r, Nat.le_trans hr (Nat.le_of_lt hlt), hread⟩
      | const b =>
          have hsub' : SynDepends c i (Wire.const b) := by
            simpa only [hsrc] using hsub
          cases hsub'

private theorem gateValue_indep_of_unique_later_reader
    (c : Circuit) (hwf : WF c)
    {i n g : Nat}
    (hn : n < c.length) (hg : g < n)
    (hdeg : inpOutDeg c i = 1)
    (hnread : gateReads c n (Wire.inp i)) :
    ∀ x y : Nat → Bool,
      (∀ t : Nat, t ≠ i → x t = y t) →
      gateValue c x g = gateValue c y g := by
  intro x y hagree
  have hnot : ¬ SynDepends c i (Wire.gate g) := by
    intro hdep
    have hgLen : g < c.length := by omega
    obtain ⟨q, hqg, hread⟩ :=
      synDepends_gate_has_input_reader c hwf hdep rfl hgLen
    have hq : q < c.length := by omega
    have hqn : q = n :=
      inp_reader_unique_of_outDeg_one c i q n hdeg hq hn hread hnread
    omega
  exact CircuitTwoBadBridge.gateValue_eq_of_not_synDepends
    c hwf (by omega) hnot x y hagree

private def bitCount (b : Bool) : Nat :=
  if b then 1 else 0

private theorem popcountBelow4_eq_named
    (x : Nat → Bool)
    {i r j k : Nat}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hir : i ≠ r) (hij : i ≠ j) (hik : i ≠ k)
    (hrj : r ≠ j) (hrk : r ≠ k) (hjk : j ≠ k) :
    popcountBelow 4 x =
      bitCount (x i) + bitCount (x r) + bitCount (x j) + bitCount (x k) := by
  have hcases (v : Nat) (hv : v < 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  have hpop :
      popcountBelow 4 x =
        bitCount (x 0) + bitCount (x 1) + bitCount (x 2) + bitCount (x 3) := by
    calc
      popcountBelow 4 x = popcountBelow 3 x + (if x 3 then 1 else 0) := by
        simpa only [show 4 = 3 + 1 from rfl] using popcountBelow_succ 3 x
      _ = popcountBelow 2 x + (if x 2 then 1 else 0) +
            (if x 3 then 1 else 0) := by
        rw [show 3 = 2 + 1 from rfl, popcountBelow_succ]
      _ = popcountBelow 1 x + (if x 1 then 1 else 0) +
            (if x 2 then 1 else 0) + (if x 3 then 1 else 0) := by
        rw [show 2 = 1 + 1 from rfl, popcountBelow_succ]
      _ = bitCount (x 0) + bitCount (x 1) + bitCount (x 2) +
            bitCount (x 3) := by
        rw [show 1 = 0 + 1 from rfl, popcountBelow_succ]
        simp [popcountBelow, bitCount]
  rcases hcases i hi with rfl | rfl | rfl | rfl <;>
  rcases hcases r hr with rfl | rfl | rfl | rfl <;>
  rcases hcases j hj with rfl | rfl | rfl | rfl <;>
  rcases hcases k hk with rfl | rfl | rfl | rfl <;>
  all_goals
    first
    | omega
    | (simp_all [bitCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> omega)

private theorem mod40CountFlips
    (w : Nat) (v : Bool)
    (hw : w = 0 ∨ w = 2) :
    decide ((w + bitCount v) % 3 = 0) ≠
      decide ((w + bitCount (!v)) % 3 = 0) := by
  rcases hw with h | h <;> cases v <;> simp [h, bitCount]

private theorem mod40_flips_k_on_diagonal
    (x : Nat → Bool)
    {i r j k : Nat}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hir : i ≠ r) (hij : i ≠ j) (hik : i ≠ k)
    (hrj : r ≠ j) (hrk : r ≠ k) (hjk : j ≠ k)
    (hdiag : x j = xor (x i) (x r)) :
    MOD 3 0 4 x ≠
      MOD 3 0 4 (upd x k (!(x k))) := by
  have hpopX := popcountBelow4_eq_named x hi hr hj hk
    hir hij hik hrj hrk hjk
  have hpopY := popcountBelow4_eq_named
    (upd x k (!(x k))) hi hr hj hk hir hij hik hrj hrk hjk
  have hix : (upd x k (!(x k))) i = x i := by
    simp [upd, hik]
  have hrx : (upd x k (!(x k))) r = x r := by
    simp [upd, hrk]
  have hjx : (upd x k (!(x k))) j = x j := by
    simp [upd, hjk]
  have hkx : (upd x k (!(x k))) k = !(x k) := by
    simp [upd]
  have hsum : bitCount (x i) + bitCount (x r) + bitCount (x j) = 0 ∨
      bitCount (x i) + bitCount (x r) + bitCount (x j) = 2 := by
    cases hxi : x i <;> cases hxr : x r <;>
      simp [bitCount, hdiag, hxi, hxr]
  have hpopX' : popcountBelow 4 x =
      (bitCount (x i) + bitCount (x r) + bitCount (x j)) + bitCount (x k) := by
    simpa [Nat.add_assoc] using hpopX
  have hpopY' : popcountBelow 4 (upd x k (!(x k))) =
      (bitCount (x i) + bitCount (x r) + bitCount (x j)) +
        bitCount (!(x k)) := by
    simpa only [hix, hrx, hjx, hkx, Nat.add_assoc] using hpopY
  unfold MOD
  rw [hpopX', hpopY']
  exact mod40CountFlips
    (bitCount (x i) + bitCount (x r) + bitCount (x j))
    (x k) hsum

private theorem gateValue_prefix_operand_eq
    (c : Circuit) (hwf : WF c)
    {k p : Nat} (hp : p < c.length)
    (hnoRead : ¬ gateReads c p (Wire.inp k))
    (x y : Nat → Bool)
    (hinput : ∀ t : Nat, t ≠ k → x t = y t)
    (hprefix : ∀ q : Nat, q < p →
      gateValue c x q = gateValue c y q)
    {w : Wire}
    (hoperand : (c.getD p GATE_DEFAULT).lhs = w ∨
      (c.getD p GATE_DEFAULT).rhs = w) :
    getWire x (runCircuitAux x [] c) w =
      getWire y (runCircuitAux y [] c) w := by
  cases w with
  | inp t =>
      by_cases htk : t = k
      · subst t
        rcases hoperand with hL | hR
        · exact False.elim (hnoRead (Or.inl hL))
        · exact False.elim (hnoRead (Or.inr hR))
      · exact hinput t htk
  | gate q =>
      have hread : gateReads c p (Wire.gate q) := by
        rcases hoperand with hL | hR
        · exact Or.inl hL
        · exact Or.inr hR
      have hq : q < p := lt_of_gateReads_gate c hwf hp hread
      simpa [getWire, gateValue] using hprefix q hq
  | const b => rfl

theorem andLike_blocked_right
    (a b cc v : Bool) :
    evalGate (.andLike a b cc) v b = cc := by
  cases a <;> cases b <;> cases cc <;> cases v <;> rfl

theorem andLike_blocked_left
    (a b cc v : Bool) :
    evalGate (.andLike a b cc) a v = cc := by
  cases a <;> cases b <;> cases cc <;> cases v <;> rfl

private theorem gateValues_equal_if_unique_reader_gate_value_same
    (c : Circuit) (hwf : WFFrom 0 c)
    {k n : Nat}
    (hn : n < c.length)
    (hkDeg : inpOutDeg c k = 1)
    (hnread : gateReads c n (Wire.inp k))
    (x y : Nat → Bool)
    (hinput : ∀ t : Nat, t ≠ k → x t = y t)
    (hnvalue : gateValue c x n = gateValue c y n) :
    ∀ p : Nat, p < c.length → gateValue c x p = gateValue c y p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
      intro hp
      by_cases hpn : p = n
      · subst p
        exact hnvalue
      · have hnoRead : ¬ gateReads c p (Wire.inp k) := by
          intro hread
          have hpEq : p = n :=
            inp_reader_unique_of_outDeg_one c k p n hkDeg hp hn hread hnread
          exact hpn hpEq
        have hlocalX := runCircuitAux_getD_local x [] c hwf hp
        have hlocalY := runCircuitAux_getD_local y [] c hwf hp
        have hleft := gateValue_prefix_operand_eq
          c hwf hp hnoRead x y hinput
          (fun q hq => ih q hq (by omega))
          (w := (c.getD p GATE_DEFAULT).lhs) (Or.inl rfl)
        have hright := gateValue_prefix_operand_eq
          c hwf hp hnoRead x y hinput
          (fun q hq => ih q hq (by omega))
          (w := (c.getD p GATE_DEFAULT).rhs) (Or.inr rfl)
        change gateValue c x p = gateValue c y p
        unfold gateValue
        rw [hlocalX, hlocalY]
        change
          evalGate (c.getD p GATE_DEFAULT).fn
            (computedWireFrom x [] c (c.getD p GATE_DEFAULT).lhs)
            (computedWireFrom x [] c (c.getD p GATE_DEFAULT).rhs) =
          evalGate (c.getD p GATE_DEFAULT).fn
            (computedWireFrom y [] c (c.getD p GATE_DEFAULT).lhs)
            (computedWireFrom y [] c (c.getD p GATE_DEFAULT).rhs)
        have hleft' :
            computedWireFrom x [] c (c.getD p GATE_DEFAULT).lhs =
              computedWireFrom y [] c (c.getD p GATE_DEFAULT).lhs := by
          simpa [computedWireFrom] using hleft
        have hright' :
            computedWireFrom x [] c (c.getD p GATE_DEFAULT).rhs =
              computedWireFrom y [] c (c.getD p GATE_DEFAULT).rhs := by
          simpa [computedWireFrom] using hright
        rw [hleft', hright']

theorem circuitOutput_equal_if_unique_reader_gate_value_same
    (c : Circuit) (hwf : WFFrom 0 c)
    {k n : Nat}
    (hn : n < c.length)
    (hkDeg : inpOutDeg c k = 1)
    (hnread : gateReads c n (Wire.inp k))
    (x y : Nat → Bool)
    (hinput : ∀ t : Nat, t ≠ k → x t = y t)
    (hnvalue : gateValue c x n = gateValue c y n) :
    circuitOutput c x = circuitOutput c y := by
  have hvalues := gateValues_equal_if_unique_reader_gate_value_same
    c hwf hn hkDeg hnread x y hinput hnvalue
  have hpos : 0 < c.length := by omega
  rw [circuitOutput_eq_gateValue_last c x hpos,
      circuitOutput_eq_gateValue_last c y hpos]
  exact hvalues (c.length - 1) (by omega)

/-- Under `x j = x i XOR x r`, the MOD target changes when the unique
    degree-one input `k` is flipped: the other three input bits have weight
    zero or two. -/
theorem mod40_flips_degree_one_input_on_diagonal
    (x : Nat → Bool)
    {i r j k : Nat}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hir : i ≠ r) (hij : i ≠ j) (hik : i ≠ k)
    (hrj : r ≠ j) (hrk : r ≠ k) (hjk : j ≠ k)
    (hdiag : x j = xor (x i) (x r)) :
    MOD 3 0 4 x ≠ MOD 3 0 4 (upd x k (!(x k))) :=
  mod40_flips_k_on_diagonal x hi hr hj hk hir hij hik hrj hrk hjk hdiag

private theorem mod40CountFlips2or3
    (w : Nat) (v : Bool)
    (hw : w = 2 ∨ w = 3) :
    decide ((w + bitCount v) % 3 = 0) ≠
      decide ((w + bitCount (!v)) % 3 = 0) := by
  rcases hw with h | h <;> cases v <;> simp [h, bitCount]

/-- If two designated inputs are true, the target remains sensitive to the
    degree-one input `k` for either value of the third designated input.
-/
theorem mod40_flips_degree_one_input_when_two_true
    (x : Nat → Bool)
    {i r j k : Nat}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hir : i ≠ r) (hij : i ≠ j) (hik : i ≠ k)
    (hrj : r ≠ j) (hrk : r ≠ k) (hjk : j ≠ k)
    (hxi : x i = true) (hxr : x r = true) :
    MOD 3 0 4 x ≠
      MOD 3 0 4 (upd x k (!(x k))) := by
  have hpopX := popcountBelow4_eq_named x hi hr hj hk
    hir hij hik hrj hrk hjk
  have hpopY := popcountBelow4_eq_named
    (upd x k (!(x k))) hi hr hj hk hir hij hik hrj hrk hjk
  have hix : (upd x k (!(x k))) i = x i := by
    simp [upd, hik]
  have hrx : (upd x k (!(x k))) r = x r := by
    simp [upd, hrk]
  have hjx : (upd x k (!(x k))) j = x j := by
    simp [upd, hjk]
  have hkx : (upd x k (!(x k))) k = !(x k) := by
    simp [upd]
  have hsum :
      bitCount (x i) + bitCount (x r) + bitCount (x j) = 2 ∨
      bitCount (x i) + bitCount (x r) + bitCount (x j) = 3 := by
    cases hxj : x j <;>
      simp [bitCount, hxi, hxr]
  have hpopX' : popcountBelow 4 x =
      (bitCount (x i) + bitCount (x r) + bitCount (x j)) +
        bitCount (x k) := by
    simpa [Nat.add_assoc] using hpopX
  have hpopY' : popcountBelow 4 (upd x k (!(x k))) =
      (bitCount (x i) + bitCount (x r) + bitCount (x j)) +
        bitCount (!(x k)) := by
    simpa only [hix, hrx, hjx, hkx, Nat.add_assoc] using hpopY
  unfold MOD
  rw [hpopX', hpopY']
  exact mod40CountFlips2or3
    (bitCount (x i) + bitCount (x r) + bitCount (x j))
    (x k) hsum

/-- If `G` is invariant under changing `j`, then it is constantly enabling
    on all inputs. Steps 1–3 are formalized internally via syntactic
    dependence, the MOD derivative on the diagonal, and two coordinate
    updates. -/
theorem canonical40_other_and_operand_enabling_everywhere
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 0 4) c)
    {i r j k n g : Nat} {a b cc : Bool}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hir : i ≠ r)
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r)
    (hn : n < c.length)
    (hnFn : (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hnL : (c.getD n GATE_DEFAULT).lhs = Wire.inp k)
    (hnR : (c.getD n GATE_DEFAULT).rhs = Wire.gate g)
    (hg : g < n)
    (hkDeg : inpOutDeg c k = 1)
    (hIndep : ∀ x y : Nat → Bool,
      (∀ t : Nat, t ≠ j → x t = y t) →
      gateValue c x g = gateValue c y g) :
    ∀ x : Nat → Bool, gateValue c x g = !b := by
  have hkRead : gateReads c n (Wire.inp k) := Or.inl hnL
  have hindepK : ∀ x y : Nat → Bool,
      (∀ t : Nat, t ≠ k → x t = y t) →
      gateValue c x g = gateValue c y g :=
    gateValue_indep_of_unique_later_reader
      c hmin.wf hn hg hkDeg hkRead
  have hNblock : ∀ x : Nat → Bool,
      gateValue c x g = b → gateValue c x n = cc := by
    intro x hG
    have hlocal := runCircuitAux_getD_local x [] c hmin.wf hn
    have hvalue :
        gateValue c x n =
          evalGate (.andLike a b cc) (x k) (gateValue c x g) := by
      simpa only [hnFn, hnL, hnR, computedWireFrom,
        List.nil_append, getWire, gateValue] using hlocal
    calc
      gateValue c x n =
          evalGate (.andLike a b cc) (x k) (gateValue c x g) := hvalue
      _ = cc := by
        rw [hG]
        exact andLike_blocked_right a b cc (x k)
  have hdiag : ∀ x : Nat → Bool,
      x j = xor (x i) (x r) → gateValue c x g = !b := by
    intro x hdiag
    by_cases hxb : gateValue c x g = b
    · let y := upd x k (!(x k))
      have hxy : ∀ t : Nat, t ≠ k → x t = y t := by
        intro t htk
        simp [y, upd, htk]
      have hgy : gateValue c y g = b := by
        calc
          gateValue c y g = gateValue c x g :=
            (hindepK x y hxy).symm
          _ = b := hxb
      have hnvalue : gateValue c x n = gateValue c y n := by
        calc
          gateValue c x n = cc := hNblock x hxb
          _ = gateValue c y n := (hNblock y hgy).symm
      have houts := circuitOutput_equal_if_unique_reader_gate_value_same
        c hmin.wf hn hkDeg hkRead x y hxy hnvalue
      have htarget := mod40_flips_degree_one_input_on_diagonal
        x hi hr hj hk hir hij hik hjr.symm hkr.symm hjk hdiag
      have hcompX := hmin.computes x
      have hcompY := hmin.computes y
      exact False.elim (htarget (hcompX.symm.trans (houts.trans hcompY)))
    · cases hval : gateValue c x g <;> cases b <;> simp_all
  intro x
  let y := upd x j (xor (x i) (x r))
  let z := upd y k false
  have hxy : ∀ t : Nat, t ≠ j → x t = y t := by
    intro t ht
    simp [y, upd, ht]
  have hyz : ∀ t : Nat, t ≠ k → y t = z t := by
    intro t ht
    simp [z, upd, ht]
  have hzdiag : z j = xor (z i) (z r) := by
    simp [z, y, upd, hij, hik, hjk, hjr.symm, hkr.symm]
  calc
    gateValue c x g = gateValue c y g := hIndep x y hxy
    _ = gateValue c z g := hindepK y z hyz
    _ = !b := hdiag z hzdiag

/-- The enabling bridge contradicts minimality, so the second operand must
    genuinely depend on `j`. -/
theorem canonical40_other_and_operand_depends_on_j
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 0 4) c)
    {i r j k n g : Nat} {a b cc : Bool}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hir : i ≠ r)
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r)
    (hn : n < c.length) (hnInternal : n + 1 < c.length)
    (hnFn : (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hnL : (c.getD n GATE_DEFAULT).lhs = Wire.inp k)
    (hnR : (c.getD n GATE_DEFAULT).rhs = Wire.gate g)
    (hg : g < n) (hkDeg : inpOutDeg c k = 1) :
    ∃ x y : Nat → Bool,
      (∀ t : Nat, t ≠ j → x t = y t) ∧
      gateValue c x g ≠ gateValue c y g := by
  apply Classical.byContradiction
  intro h
  have hIndep : ∀ x y : Nat → Bool,
      (∀ t : Nat, t ≠ j → x t = y t) →
      gateValue c x g = gateValue c y g := by
    intro x y hagree
    apply Classical.byContradiction
    intro hne
    exact h ⟨x, y, hagree, hne⟩
  have henabling := canonical40_other_and_operand_enabling_everywhere
    c hmin hi hr hj hk hij hik hir hjk hjr hkr hn hnFn hnL hnR hg
    hkDeg hIndep
  exact enabling_operand_everywhere_impossible
    c hmin hn hnInternal hnFn hnL hnR henabling

/-- Symmetric orientation: the direct AND reads the degree-one input `k`
    on the right, while its other operand is the earlier gate `g`. -/
theorem canonical40_other_and_operand_enabling_everywhere_right
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 0 4) c)
    {i r j k n g : Nat} {a b cc : Bool}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hir : i ≠ r)
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r)
    (hn : n < c.length)
    (hnFn : (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hnL : (c.getD n GATE_DEFAULT).lhs = Wire.gate g)
    (hnR : (c.getD n GATE_DEFAULT).rhs = Wire.inp k)
    (hg : g < n)
    (hkDeg : inpOutDeg c k = 1)
    (hIndep : ∀ x y : Nat → Bool,
      (∀ t : Nat, t ≠ j → x t = y t) →
      gateValue c x g = gateValue c y g) :
    ∀ x : Nat → Bool, gateValue c x g = !a := by
  have hkRead : gateReads c n (Wire.inp k) := Or.inr hnR
  have hindepK : ∀ x y : Nat → Bool,
      (∀ t : Nat, t ≠ k → x t = y t) →
      gateValue c x g = gateValue c y g :=
    gateValue_indep_of_unique_later_reader
      c hmin.wf hn hg hkDeg hkRead
  have hNblock : ∀ x : Nat → Bool,
      gateValue c x g = a → gateValue c x n = cc := by
    intro x hG
    have hlocal := runCircuitAux_getD_local x [] c hmin.wf hn
    have hvalue :
        gateValue c x n =
          evalGate (.andLike a b cc) (gateValue c x g) (x k) := by
      simpa only [hnFn, hnL, hnR, computedWireFrom,
        List.nil_append, getWire, gateValue] using hlocal
    calc
      gateValue c x n =
          evalGate (.andLike a b cc) (gateValue c x g) (x k) := hvalue
      _ = cc := by
        rw [hG]
        exact andLike_blocked_left a b cc (x k)
  have hdiag : ∀ x : Nat → Bool,
      x j = xor (x i) (x r) → gateValue c x g = !a := by
    intro x hdiag
    by_cases hxa : gateValue c x g = a
    · let y := upd x k (!(x k))
      have hxy : ∀ t : Nat, t ≠ k → x t = y t := by
        intro t htk
        simp [y, upd, htk]
      have hgy : gateValue c y g = a := by
        calc
          gateValue c y g = gateValue c x g :=
            (hindepK x y hxy).symm
          _ = a := hxa
      have hnvalue : gateValue c x n = gateValue c y n := by
        calc
          gateValue c x n = cc := hNblock x hxa
          _ = gateValue c y n := (hNblock y hgy).symm
      have houts := circuitOutput_equal_if_unique_reader_gate_value_same
        c hmin.wf hn hkDeg hkRead x y hxy hnvalue
      have htarget := mod40_flips_degree_one_input_on_diagonal
        x hi hr hj hk hir hij hik hjr.symm hkr.symm hjk hdiag
      have hcompX := hmin.computes x
      have hcompY := hmin.computes y
      exact False.elim (htarget (hcompX.symm.trans (houts.trans hcompY)))
    · cases hval : gateValue c x g <;> cases a <;> simp_all
  intro x
  let y := upd x j (xor (x i) (x r))
  let z := upd y k false
  have hxy : ∀ t : Nat, t ≠ j → x t = y t := by
    intro t ht
    simp [y, upd, ht]
  have hyz : ∀ t : Nat, t ≠ k → y t = z t := by
    intro t ht
    simp [z, upd, ht]
  have hzdiag : z j = xor (z i) (z r) := by
    simp [z, y, upd, hij, hik, hjk, hjr.symm, hkr.symm]
  calc
    gateValue c x g = gateValue c y g := hIndep x y hxy
    _ = gateValue c z g := hindepK y z hyz
    _ = !a := hdiag z hzdiag

/-- The right-input orientation has the same dependence consequence:
    otherwise the left operand would be constantly enabling and the direct
    AND consumer would be degenerate. -/
theorem canonical40_other_and_operand_depends_on_j_right
    (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 0 4) c)
    {i r j k n g : Nat} {a b cc : Bool}
    (hi : i < 4) (hr : r < 4) (hj : j < 4) (hk : k < 4)
    (hij : i ≠ j) (hik : i ≠ k) (hir : i ≠ r)
    (hjk : j ≠ k) (hjr : j ≠ r) (hkr : k ≠ r)
    (hn : n < c.length) (hnInternal : n + 1 < c.length)
    (hnFn : (c.getD n GATE_DEFAULT).fn = GateFn.andLike a b cc)
    (hnL : (c.getD n GATE_DEFAULT).lhs = Wire.gate g)
    (hnR : (c.getD n GATE_DEFAULT).rhs = Wire.inp k)
    (hg : g < n) (hkDeg : inpOutDeg c k = 1) :
    ∃ x y : Nat → Bool,
      (∀ t : Nat, t ≠ j → x t = y t) ∧
      gateValue c x g ≠ gateValue c y g := by
  apply Classical.byContradiction
  intro h
  have hIndep : ∀ x y : Nat → Bool,
      (∀ t : Nat, t ≠ j → x t = y t) →
      gateValue c x g = gateValue c y g := by
    intro x y hagree
    apply Classical.byContradiction
    intro hne
    exact h ⟨x, y, hagree, hne⟩
  have henabling := canonical40_other_and_operand_enabling_everywhere_right
    c hmin hi hr hj hk hij hik hir hjk hjr hkr hn hnFn hnL hnR hg
    hkDeg hIndep
  exact enabling_left_operand_everywhere_impossible
    c hmin hn hnInternal hnFn hnL hnR henabling

end L4Parity
