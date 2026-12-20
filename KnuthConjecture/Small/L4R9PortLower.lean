import KnuthConjecture.Small.L4Canonical
import KnuthConjecture.Small.L4R9LinearKernel
import KnuthConjecture.Small.R1BridgeClosed

set_option autoImplicit false
namespace L4R9PortLower
open L4Parity
open L4R9LinearKernel
open L4R9LinearKernel.BVec
open R1Star
open CircuitTwoBadBridge

abbrev Lin4 := BVec 4

def vec4 (b0 b1 b2 b3 : Bool) : Lin4 :=
  .cons b0 (.cons b1 (.cons b2 (.cons b3 .nil)))

def basis4 : Nat → Lin4
  | 0 => vec4 true false false false
  | 1 => vec4 false true false false
  | 2 => vec4 false false true false
  | 3 => vec4 false false false true
  | _ => BVec.zero

def bit4 (v : Lin4) : Nat → Bool :=
  match v with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 .nil))) =>
      fun
      | 0 => b0
      | 1 => b1
      | 2 => b2
      | 3 => b3
      | _ => false

 theorem dot_basis4
    (i : Nat) (d : Lin4) :
    BVec.dot (basis4 i) d = bit4 d i := by
  cases d with
  | cons b0 d =>
    cases d with
    | cons b1 d =>
      cases d with
      | cons b2 d =>
        cases d with
        | cons b3 d =>
          cases d
          cases i with
          | zero => simp [basis4, vec4, bit4, BVec.dot]
          | succ i =>
            cases i with
            | zero => simp [basis4, vec4, bit4, BVec.dot]
            | succ i =>
              cases i with
              | zero => simp [basis4, vec4, bit4, BVec.dot]
              | succ i =>
                cases i with
                | zero => simp [basis4, vec4, bit4, BVec.dot]
                | succ i => simp [basis4, bit4]

/-- Primary-coordinate part of the affine signature of a wire. -/
def getMask (prior : List Lin4) : Wire → Lin4
  | .inp i => basis4 i
  | .gate k => prior.getD k BVec.zero
  | .const _ => BVec.zero

def gateMask (prior : List Lin4) (gd : GateDef) : Lin4 :=
  match gd.fn with
  | .xorLike _ => BVec.bxor (getMask prior gd.lhs) (getMask prior gd.rhs)
  | .andLike _ _ _ => BVec.zero

def runMaskAux : List Lin4 → Circuit → List Lin4
  | prior, [] => prior
  | prior, gd :: rest =>
      let v := gateMask prior gd
      runMaskAux (prior ++ [v]) rest

def runMask (c : Circuit) : List Lin4 := runMaskAux [] c

def linearMask (c : Circuit) (w : Wire) : Lin4 := getMask (runMask c) w

 theorem runMaskAux_length
    (prior : List Lin4) (c : Circuit) :
    (runMaskAux prior c).length = prior.length + c.length := by
  induction c generalizing prior with
  | nil => simp [runMaskAux]
  | cons gd rest ih =>
      simp [runMaskAux, ih, Nat.add_assoc, Nat.add_comm]

 theorem runMaskAux_append
    (prior : List Lin4) (xs ys : Circuit) :
    runMaskAux prior (xs ++ ys) =
      runMaskAux (runMaskAux prior xs) ys := by
  induction xs generalizing prior with
  | nil => rfl
  | cons gd rest ih =>
      simp [runMaskAux, ih]

 theorem runMaskAux_prefix
    (prior : List Lin4) (c : Circuit) :
    ∃ tail : List Lin4,
      runMaskAux prior c = prior ++ tail := by
  induction c generalizing prior with
  | nil => exact ⟨[], by simp [runMaskAux]⟩
  | cons gd rest ih =>
      let v := gateMask prior gd
      obtain ⟨tail, htail⟩ := ih (prior ++ [v])
      refine ⟨v :: tail, ?_⟩
      simp [runMaskAux, v, htail, List.append_assoc]

 theorem getD_append_left
    {α : Type} (xs ys : List α) (d : α)
    {k : Nat} (hk : k < xs.length) :
    (xs ++ ys).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons a xs ih =>
      cases k with
      | zero => rfl
      | succ k =>
        exact ih (Nat.lt_of_succ_lt_succ hk)

 theorem getD_append_at_length
    {α : Type} (xs : List α) (a d : α) (ys : List α) :
    (xs ++ a :: ys).getD xs.length d = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp

 theorem runMaskAux_old_getD
    (prior : List Lin4) (c : Circuit)
    {k : Nat} (hk : k < prior.length) :
    (runMaskAux prior c).getD k BVec.zero =
      prior.getD k BVec.zero := by
  obtain ⟨tail, htail⟩ := runMaskAux_prefix prior c
  rw [htail]
  exact getD_append_left prior tail BVec.zero hk

theorem runMaskAux_and_getD_zero
    (prior : List Lin4) (c : Circuit)
    {k : Nat} (hk : k < c.length)
    {a b cc : Bool}
    (hfn : (c.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc) :
    (runMaskAux prior c).getD (prior.length + k) BVec.zero =
      BVec.zero := by
  induction c generalizing prior k with
  | nil => simp at hk
  | cons gd rest ih =>
      cases k with
      | zero =>
        have hhead : gd.fn = GateFn.andLike a b cc := by simpa using hfn
        let v := gateMask prior gd
        have hv : v = BVec.zero := by simp [v, gateMask, hhead]
        obtain ⟨tail, htail⟩ := runMaskAux_prefix (prior ++ [v]) rest
        rw [show runMaskAux prior (gd :: rest) =
          runMaskAux (prior ++ [v]) rest by rfl]
        rw [htail, hv]
        simp [List.append_assoc]
      | succ k =>
        have hk' : k < rest.length := Nat.lt_of_succ_lt_succ hk
        have hfn' : (rest.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc := by
          simpa using hfn
        let v := gateMask prior gd
        have h := ih (prior ++ [v]) hk' hfn'
        simpa [runMaskAux, v, Nat.add_assoc, Nat.add_comm] using h

/-- Distinct primary/XOR wires that directly feed andLike gates. -/
def distinctPorts (c : Circuit) : List Wire :=
  (nonlinearPortWires c).eraseDups

def portRows (c : Circuit) : List Lin4 :=
  (distinctPorts c).map (linearMask c)

 theorem portRows_length (c : Circuit) :
    (portRows c).length = p_A c := by
  simp [portRows, distinctPorts, p_A]

 theorem portRows_annihilator_of_pA_lt_four
    (c : Circuit)
    (hp : p_A c < 4) :
    ∃ d : Lin4,
      d ≠ BVec.zero ∧
      ∀ w, w ∈ distinctPorts c →
        BVec.dot (linearMask c w) d = false := by
  have hlen : (portRows c).length < 4 := by
    rw [portRows_length]
    exact hp
  obtain ⟨d, hd, hkernel⟩ :=
    BVec.exists_nonzero_kernel 4 (portRows c) hlen
  refine ⟨d, hd, ?_⟩
  intro w hw
  apply hkernel (linearMask c w)
  unfold portRows
  exact List.mem_map.mpr ⟨w, hw, rfl⟩

 theorem mem_distinctPorts_iff
    (c : Circuit) (w : Wire) :
    w ∈ distinctPorts c ↔ w ∈ nonlinearPortWires c := by
  simp [distinctPorts]

/-- A current andLike operand that is primary or xorLike is one of the ports. -/
theorem nonlinear_operand_mem_ports
    (c : Circuit)
    {q : Nat} (hq : q < c.length)
    {a b cc : Bool}
    (hfn : (c.getD q GATE_DEFAULT).fn = GateFn.andLike a b cc)
    {w : Wire}
    (hread : gateReads c q w)
    (hkind : isPrimaryOrXorWireB c w = true) :
    w ∈ distinctPorts c := by
  rw [mem_distinctPorts_iff]
  unfold nonlinearPortWires
  apply List.mem_flatMap.2
  refine ⟨q, by simpa using hq, ?_⟩
  dsimp
  rw [hfn]
  have hgd : c.getD q GATE_DEFAULT = c.get ⟨q, hq⟩ :=
    getD_eq_get c q hq
  rcases hread with hL | hR
  · rw [List.mem_append]
    have hL' : (c.get ⟨q, hq⟩).lhs = w := by
      rw [← hgd]
      exact hL
    have hkind' : isPrimaryOrXorWireB c (c.get ⟨q, hq⟩).lhs = true := by
      rw [hL']
      exact hkind
    have hL'' : c[q].lhs = w := by simpa using hL'
    have hkind'' : isPrimaryOrXorWireB c c[q].lhs = true := by
      simpa using hkind'
    exact Or.inl (by
      have hmem : w ∈ singletonIfPort c w := by
        unfold singletonIfPort
        rw [hkind]
        simp
      have htarget : w ∈ singletonIfPort c c[q].lhs := by
        rw [hL'']
        exact hmem
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
        hL'] using htarget)
  · rw [List.mem_append]
    have hR' : (c.get ⟨q, hq⟩).rhs = w := by
      rw [← hgd]
      exact hR
    have hkind' : isPrimaryOrXorWireB c (c.get ⟨q, hq⟩).rhs = true := by
      rw [hR']
      exact hkind
    have hR'' : c[q].rhs = w := by simpa using hR'
    have hkind'' : isPrimaryOrXorWireB c c[q].rhs = true := by
      simpa using hkind'
    exact Or.inr (by
      have hmem : w ∈ singletonIfPort c w := by
        unfold singletonIfPort
        rw [hkind]
        simp
      have htarget : w ∈ singletonIfPort c c[q].rhs := by
        rw [hR'']
        exact hmem
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
        hR'] using htarget)

/-- The directional assignment associated with a Boolean vector. -/
def shiftBy (x : Nat → Bool) (d : Lin4) : Nat → Bool :=
  fun i => xor (x i) (bit4 d i)

 theorem input_shift_delta
    (x : Nat → Bool) (d : Lin4) (i : Nat) :
    xor (x i) (shiftBy x d i) =
      BVec.dot (basis4 i) d := by
  rw [dot_basis4]
  unfold shiftBy
  cases x i <;> cases bit4 d i <;> rfl

/-- Relation maintained between two executions and the symbolic mask run. -/
def RunDelta
    (d : Lin4)
    (vx vy : List Bool)
    (vm : List Lin4) : Prop :=
  vx.length = vm.length ∧
  vy.length = vm.length ∧
  ∀ k, k < vm.length →
    xor (vx.getD k false) (vy.getD k false) =
      BVec.dot (vm.getD k BVec.zero) d

 theorem RunDelta.nil (d : Lin4) : RunDelta d [] [] [] := by
  simp [RunDelta]

 theorem getWire_delta
    (d : Lin4)
    (x : Nat → Bool)
    (vx vy : List Bool)
    (vm : List Lin4)
    (hrel : RunDelta d vx vy vm)
    {w : Wire}
    (href : wireRefOk vm.length w) :
    xor (getWire x vx w) (getWire (shiftBy x d) vy w) =
      BVec.dot (getMask vm w) d := by
  cases w with
  | inp i =>
      simpa [getWire, getMask] using input_shift_delta x d i
  | const b =>
      simp [getWire, getMask]
  | gate k =>
      have hk : k < vm.length := by simpa [wireRefOk] using href
      have hxlen := hrel.1
      have hylen := hrel.2.1
      have hkx : k < vx.length := by omega
      have hky : k < vy.length := by omega
      simpa [getWire, getMask] using hrel.2.2 k hk

 theorem runDelta_snoc
    (d : Lin4)
    (vx vy : List Bool) (vm : List Lin4)
    (hrel : RunDelta d vx vy vm)
    (x y : Bool) (m : Lin4)
    (hnew : xor x y = BVec.dot m d) :
    RunDelta d (vx ++ [x]) (vy ++ [y]) (vm ++ [m]) := by
  refine ⟨by simp [hrel.1], by simp [hrel.2.1], ?_⟩
  intro k hk
  by_cases hold : k < vm.length
  · have hkx : k < vx.length := by
      rw [hrel.1]
      exact hold
    have hky : k < vy.length := by
      rw [hrel.2.1]
      exact hold
    rw [getD_append_left vx [x] false hkx]
    rw [getD_append_left vy [y] false hky]
    rw [getD_append_left vm [m] BVec.zero hold]
    exact hrel.2.2 k hold
  · have hkEq : k = vm.length := by
      simp at hk
      omega
    subst k
    have hx : (vx ++ [x]).getD vm.length false = x := by
      rw [← hrel.1]
      exact getD_append_at_length vx x false []
    have hy : (vy ++ [y]).getD vm.length false = y := by
      rw [← hrel.2.1]
      exact getD_append_at_length vy y false []
    rw [hx, hy]
    rw [getD_append_at_length vm m BVec.zero []]
    exact hnew

theorem runCircuitAux_append_local
    (x : Nat → Bool) (prior : List Bool)
    (xs ys : Circuit) :
    runCircuitAux x prior (xs ++ ys) =
      runCircuitAux x prior xs ++
        runCircuitAux x (prior ++ runCircuitAux x prior xs) ys := by
  induction xs generalizing prior with
  | nil => simp [runCircuitAux]
  | cons gd rest ih =>
      simp [runCircuitAux, ih]

theorem getD_append_gate_boundary
    (pre : Circuit) (gd : GateDef) (rest : Circuit) :
    (pre ++ gd :: rest).getD pre.length GATE_DEFAULT = gd := by
  exact getD_append_at_length pre gd GATE_DEFAULT rest

/-- A valid old gate reference sees the same mask in a prefix and full run. -/
theorem localMask_eq_full
    (whole pre suffix : Circuit)
    (hwhole : whole = pre ++ suffix)
    {w : Wire}
    (href : wireRefOk pre.length w) :
    getMask (runMask pre) w = linearMask whole w := by
  cases w with
  | inp i => rfl
  | const b => rfl
  | gate k =>
      have hk : k < pre.length := by simpa [wireRefOk] using href
      unfold linearMask runMask
      rw [hwhole, runMaskAux_append]
      exact (runMaskAux_old_getD (runMaskAux [] pre) suffix
        (by simpa [runMaskAux_length] using hk)).symm

/-- Previously processed andLike outputs have zero primary linear mask. -/
theorem localMask_and_gate_zero
    (whole pre suffix : Circuit)
    (hwhole : whole = pre ++ suffix)
    {k : Nat} (hk : k < pre.length)
    {a b cc : Bool}
    (hfn : (whole.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc) :
    (runMask pre).getD k BVec.zero = BVec.zero := by
  have hget : whole.getD k GATE_DEFAULT = pre.getD k GATE_DEFAULT := by
    rw [hwhole]
    exact getD_append_left pre suffix GATE_DEFAULT hk
  have hfnP : (pre.getD k GATE_DEFAULT).fn = GateFn.andLike a b cc := by
    rw [← hget]
    exact hfn
  simpa [runMask] using
    runMaskAux_and_getD_zero ([] : List Lin4) pre hk hfnP

/-- Every operand of the current andLike gate has zero directional mask. -/
theorem and_operand_mask_zero
    (whole pre suffix : Circuit)
    (hwhole : whole = pre ++ suffix)
    (hwf : WFFrom 0 whole)
    (d : Lin4)
    (hann :
      ∀ w, w ∈ distinctPorts whole →
        BVec.dot (linearMask whole w) d = false)
    (hsuffix : suffix ≠ [])
    {q : Nat} (hq : q = pre.length)
    {a b cc : Bool}
    (hfn : (whole.getD q GATE_DEFAULT).fn = GateFn.andLike a b cc)
    {w : Wire}
  (hread : gateReads whole q w) :
    BVec.dot (getMask (runMask pre) w) d = false := by
  have hslen : 0 < suffix.length := by
    cases suffix with
    | nil => exact False.elim (hsuffix rfl)
    | cons a rest => simp
  have hqWhole : q < whole.length := by
    rw [hwhole, hq]
    simp [hslen]
  have hrefPair := WFFrom_get 0 whole hwf q hqWhole
  have href : wireRefOk pre.length w := by
    rw [← hq]
    rcases hread with hL | hR
    · have hgd : whole.getD q GATE_DEFAULT = whole.get ⟨q, hqWhole⟩ :=
        getD_eq_get whole q hqWhole
      rw [hgd] at hL
      rw [hL] at hrefPair
      simpa using hrefPair.1
    · have hgd : whole.getD q GATE_DEFAULT = whole.get ⟨q, hqWhole⟩ :=
        getD_eq_get whole q hqWhole
      rw [hgd] at hR
      rw [hR] at hrefPair
      simpa using hrefPair.2
  cases w with
  | inp i =>
      have hkind : isPrimaryOrXorWireB whole (.inp i) = true := rfl
      have hport := nonlinear_operand_mem_ports whole hqWhole hfn hread hkind
      rw [localMask_eq_full whole pre suffix hwhole href]
      exact hann _ hport
  | const b =>
      simp [getMask]
  | gate k =>
      have hk : k < pre.length := by simpa [wireRefOk] using href
      have hkWhole : k < whole.length := by
        rw [hwhole]
        rw [List.length_append]
        omega
      cases hgate : (whole.getD k GATE_DEFAULT).fn with
      | xorLike bias =>
          have hkind : isPrimaryOrXorWireB whole (.gate k) = true := by
            have hget := getD_eq_get whole k hkWhole
            have hgate' : (whole.get ⟨k, hkWhole⟩).fn = GateFn.xorLike bias := by
              rw [← hget]
              exact hgate
            have hgate'' : whole[k].fn = GateFn.xorLike bias := by
              simpa using hgate'
            simp [isPrimaryOrXorWireB, hkWhole, isXorGateB, hgate'']
          have hport := nonlinear_operand_mem_ports whole hqWhole hfn hread hkind
          rw [localMask_eq_full whole pre suffix hwhole href]
          exact hann _ hport
      | andLike aa ab ac =>
          rw [getMask]
          rw [localMask_and_gate_zero whole pre suffix hwhole hk hgate]
          exact BVec.dot_zero_left d

/--
Process an arbitrary suffix while preserving the directional relation.
The only nonlinear step is an andLike gate; both of its operands have zero
mask because primary/XOR operands are ports and prior AND outputs have zero
primary mask by construction.
-/
theorem runDelta_extend
    (whole : Circuit)
    (hwf : WFFrom 0 whole)
    (d : Lin4)
    (hann :
      ∀ w, w ∈ distinctPorts whole →
        BVec.dot (linearMask whole w) d = false)
    (x : Nat → Bool) :
    ∀ pre suffix : Circuit,
      whole = pre ++ suffix →
      RunDelta d
        (runCircuitAux x [] pre)
        (runCircuitAux (shiftBy x d) [] pre)
        (runMask pre) →
      RunDelta d
        (runCircuitAux x [] whole)
        (runCircuitAux (shiftBy x d) [] whole)
        (runMask whole) := by
  intro pre suffix hwhole hrel
  induction suffix generalizing pre with
  | nil =>
      simpa [hwhole] using hrel
  | cons gd rest ih =>
      let q := pre.length
      have hq : q < whole.length := by
        rw [hwhole]
        simp [q]
      have hgd : whole.getD q GATE_DEFAULT = gd := by
        change whole.getD pre.length GATE_DEFAULT = gd
        rw [hwhole]
        exact getD_append_gate_boundary pre gd rest
      let vx := runCircuitAux x [] pre
      let vy := runCircuitAux (shiftBy x d) [] pre
      let vm := runMask pre
      have hlenM : vm.length = pre.length := by
        simp [vm, runMask, runMaskAux_length]
      have hrefPair := WFFrom_get 0 whole hwf q hq
      have hrefL : wireRefOk vm.length gd.lhs := by
        have hget : whole.getD q GATE_DEFAULT = whole.get ⟨q, hq⟩ :=
          getD_eq_get whole q hq
        rw [hget] at hgd
        rw [hgd] at hrefPair
        simpa [Nat.zero_add, hlenM, q] using hrefPair.1
      have hrefR : wireRefOk vm.length gd.rhs := by
        have hget : whole.getD q GATE_DEFAULT = whole.get ⟨q, hq⟩ :=
          getD_eq_get whole q hq
        rw [hget] at hgd
        rw [hgd] at hrefPair
        simpa [Nat.zero_add, hlenM, q] using hrefPair.2
      let lx := getWire x vx gd.lhs
      let rx := getWire x vx gd.rhs
      let ly := getWire (shiftBy x d) vy gd.lhs
      let ry := getWire (shiftBy x d) vy gd.rhs
      have hdl : xor lx ly = BVec.dot (getMask vm gd.lhs) d := by
        exact getWire_delta d x vx vy vm hrel hrefL
      have hdr : xor rx ry = BVec.dot (getMask vm gd.rhs) d := by
        exact getWire_delta d x vx vy vm hrel hrefR
      let mx := gateMask vm gd
      let gx := evalGate gd.fn lx rx
      let gy := evalGate gd.fn ly ry
      have hnew : xor gx gy = BVec.dot mx d := by
        cases hfn : gd.fn with
        | xorLike bias =>
            dsimp [gx, gy, mx]
            rw [hfn]
            have heval :
                xor (evalGate (GateFn.xorLike bias) lx rx)
                    (evalGate (GateFn.xorLike bias) ly ry) =
                  xor (xor lx ly) (xor rx ry) := by
              cases bias <;> cases lx <;> cases rx <;> cases ly <;>
                cases ry <;> rfl
            rw [heval, hdl, hdr]
            have hmx : gateMask vm gd =
                BVec.bxor (getMask vm gd.lhs) (getMask vm gd.rhs) := by
              simp [gateMask, hfn]
            rw [hmx, BVec.dot_bxor_left]
        | andLike a b cc =>
            have hfnWhole :
                (whole.getD q GATE_DEFAULT).fn = GateFn.andLike a b cc := by
              rw [hgd, hfn]
            have hreadWholeL : gateReads whole q gd.lhs := by
              exact Or.inl (congrArg (fun z : GateDef => z.lhs) hgd)
            have hreadWholeR : gateReads whole q gd.rhs := by
              exact Or.inr (congrArg (fun z : GateDef => z.rhs) hgd)
            have hzL := and_operand_mask_zero
              whole pre (gd :: rest) hwhole hwf d hann
              (by simp)
              (q := q) rfl hfnWhole (w := gd.lhs) hreadWholeL
            have hzR := and_operand_mask_zero
              whole pre (gd :: rest) hwhole hwf d hann
              (by simp)
              (q := q) rfl hfnWhole (w := gd.rhs) hreadWholeR
            have hEqL : lx = ly := (BVec.xor_eq_false_iff_eq lx ly).mp
              (by rw [hdl, hzL])
            have hEqR : rx = ry := (BVec.xor_eq_false_iff_eq rx ry).mp
              (by rw [hdr, hzR])
            dsimp [gx, gy, mx]
            rw [hEqL, hEqR]
            simp [gateMask, hfn]
      have hrel' :
          RunDelta d
            (runCircuitAux x [] (pre ++ [gd]))
            (runCircuitAux (shiftBy x d) [] (pre ++ [gd]))
            (runMask (pre ++ [gd])) := by
        have hs := runDelta_snoc d vx vy vm hrel gx gy mx hnew
        simpa [vx, vy, vm, gx, gy, mx,
          runCircuitAux_append_local, runMask, runMaskAux_append,
          runCircuitAux, runMaskAux] using hs
      have hwhole' : whole = (pre ++ [gd]) ++ rest := by
        simpa [List.append_assoc] using hwhole
      exact ih (pre ++ [gd]) hwhole' hrel'

 theorem fullRunDelta
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (d : Lin4)
    (hann :
      ∀ w, w ∈ distinctPorts c →
        BVec.dot (linearMask c w) d = false)
    (x : Nat → Bool) :
    RunDelta d
      (runCircuitAux x [] c)
      (runCircuitAux (shiftBy x d) [] c)
      (runMask c) := by
  apply runDelta_extend c hwf d hann x [] c rfl
  exact RunDelta.nil d

/-- Four-input popcount written explicitly; this replaces all finite tactics. -/
theorem popcountBelow4 (x : Nat → Bool) :
    popcountBelow 4 x =
      (if x 0 then 1 else 0) +
      (if x 1 then 1 else 0) +
      (if x 2 then 1 else 0) +
      (if x 3 then 1 else 0) := by
  show (List.range 4).countP (fun i => x i) = _
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  cases h0 : x 0 <;> cases h1 : x 1 <;>
    cases h2 : x 2 <;> cases h3 : x 3 <;>
    simp [List.countP, List.countP.go, h0, h1, h2, h3]

def bits4 (b0 b1 b2 b3 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | _ => false

def directionDerivative
    (f : (Nat → Bool) → Bool)
    (d : Lin4) (x : Nat → Bool) : Bool :=
  xor (f x) (f (shiftBy x d))

/--
Every nonzero four-bit direction gives a nonconstant directional derivative of
MOD_3^{0,4}.  The proof is a structural split on the four coordinates of the
arbitrary direction; there is no search tactic or truth-table decision.
-/
theorem MOD40_directionDerivative_nonconstant
    (d : Lin4) (hd : d ≠ BVec.zero) :
    ∃ x y : Nat → Bool,
      directionDerivative (MOD 3 0 4) d x ≠
        directionDerivative (MOD 3 0 4) d y := by
  cases d with
  | cons b0 d =>
    cases d with
    | cons b1 d =>
      cases d with
      | cons b2 d =>
        cases d with
        | cons b3 d =>
          cases d
          cases b0 <;> cases b1 <;> cases b2 <;> cases b3
          · exact False.elim (hd rfl)
          · refine ⟨bits4 false false true false,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false true,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false true,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false true,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false true,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false true false,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false false,
              bits4 true false false true, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false true,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false true,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false true false,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false false,
              bits4 false true false true, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false true true,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false false,
              bits4 false false true true, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false false false,
              bits4 false false true true, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]
          · refine ⟨bits4 false false true true,
              bits4 false false false false, ?_⟩
            simp [directionDerivative, shiftBy, bit4, bits4, MOD, popcountBelow4]

/-- A circuit computing MOD_3^{0,4} cannot have fewer than four ports. -/
theorem r9PortLower4_of_computes
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp : ∀ x : Nat → Bool,
      circuitOutput c x = MOD 3 0 4 x) :
    R9PortLower4 c := by
  unfold R9PortLower4
  apply Classical.byContradiction
  intro hnot
  have hp : p_A c < 4 := by omega
  obtain ⟨d, hd, hann⟩ := portRows_annihilator_of_pA_lt_four c hp
  obtain ⟨x0, x1, htarget⟩ := MOD40_directionDerivative_nonconstant d hd
  have hpos : 0 < c.length := by
    by_cases hzero : c.length = 0
    · have hnil : c = [] := List.eq_nil_of_length_eq_zero hzero
      subst c
      have hc := hcomp (bits4 false false false false)
      simp [circuitOutput, runCircuitAux, MOD, popcountBelow4, bits4] at hc
    · omega
  let last := c.length - 1
  have hlast : last < c.length := by
    dsimp [last]
    omega
  have hmaskLen : (runMask c).length = c.length := by
    simp [runMask, runMaskAux_length]
  have derivative_constant :
      ∀ x : Nat → Bool,
        directionDerivative (MOD 3 0 4) d x =
          BVec.dot ((runMask c).getD last BVec.zero) d := by
    intro x
    have hrel := fullRunDelta c hwf d hann x
    have hdelta := hrel.2.2 last (by simpa [hmaskLen] using hlast)
    have houtX := CircuitTwoBadBridge.circuitOutput_eq_gateValue_last c x hpos
    have houtY := CircuitTwoBadBridge.circuitOutput_eq_gateValue_last
      c (shiftBy x d) hpos
    unfold directionDerivative
    rw [← hcomp x, ← hcomp (shiftBy x d)]
    rw [houtX, houtY]
    simpa [gateValue] using hdelta
  apply htarget
  rw [derivative_constant x0, derivative_constant x1]

 theorem canonical40_R9PortLower4
    (c : Circuit) (hcan : L4Canonical.Canonical40 c) :
    R9PortLower4 c := by
  exact r9PortLower4_of_computes c hcan.1.1 hcan.1.2.1

end L4R9PortLower
