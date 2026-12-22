import KnuthConjecture.Foundations.BooleanRing
import KnuthConjecture.Small.L4Structural

set_option autoImplicit false
namespace R1Star

inductive SliceKind
  | left
  | middle
  | right
  deriving DecidableEq, Repr

def sliceF : SliceKind → Bool → Bool → Bool
  | .left, x, y => !x && !y
  | .middle, x, y => xor x y
  | .right, x, y => x && y

theorem sliceF_swap (k : SliceKind) (x y : Bool) : sliceF k x y = sliceF k y x := by
  cases k <;> simp only [sliceF, Bool.and_comm, Bool.xor_comm]

def target {Z : Type} (kind : Z → SliceKind) (x y : Bool) (z : Z) : Bool :=
  sliceF (kind z) x y

def dx {Z : Type} (f : Bool → Bool → Z → Bool) (y : Bool) (z : Z) : Bool :=
  xor (f false y z) (f true y z)

def dy {Z : Type} (f : Bool → Bool → Z → Bool) (x : Bool) (z : Z) : Bool :=
  xor (f x false z) (f x true z)

def dxy {Z : Type} (f : Bool → Bool → Z → Bool) (z : Z) : Bool :=
  xor (dx f false z) (dx f true z)

theorem target_dx_not_both_false
    {Z : Type} (kind : Z → SliceKind) (z : Z) :
    ¬ (dx (target kind) false z = false ∧
       dx (target kind) true z = false) := by
  cases h : kind z <;>
    simp [dx, target, sliceF, h]

theorem target_dy_not_both_false
    {Z : Type} (kind : Z → SliceKind) (z : Z) :
    ¬ (dy (target kind) false z = false ∧
       dy (target kind) true z = false) := by
  cases h : kind z <;>
    simp [dy, target, sliceF, h]

theorem target_pair_nonconstant
    {Z : Type} (kind : Z → SliceKind) (z : Z) :
    ∃ x₀ y₀ x₁ y₁,
      target kind x₀ y₀ z ≠ target kind x₁ y₁ z := by
  cases h : kind z with
  | left =>
      exact ⟨false, false, true, false, by simp [target, sliceF, h]⟩
  | middle =>
      exact ⟨false, false, true, false, by simp [target, sliceF, h]⟩
  | right =>
      exact ⟨false, false, true, true, by simp [target, sliceF, h]⟩

theorem dxy_left
    {Z : Type} (kind : Z → SliceKind) {z : Z}
    (h : kind z = .left) :
    dxy (target kind) z = true := by
  simp [dxy, dx, target, sliceF, h]

theorem dxy_middle
    {Z : Type} (kind : Z → SliceKind) {z : Z}
    (h : kind z = .middle) :
    dxy (target kind) z = false := by
  simp [dxy, dx, target, sliceF, h]

theorem target_dxy_nonconstant
    {Z : Type} (kind : Z → SliceKind)
    {zL zM : Z}
    (hL : kind zL = .left)
    (hM : kind zM = .middle) :
    dxy (target kind) zL ≠ dxy (target kind) zM := by
  rw [dxy_left kind hL, dxy_middle kind hM]
  decide

def DependsOnBool {Z : Type} (w : Bool → Z → Bool) : Prop :=
  ∃ z, w false z ≠ w true z

theorem blocker_x_depends_on_y
    {Z : Type} (kind : Z → SliceKind)
    (w : Bool → Z → Bool)
    (hzero : ∃ y z, w y z = false)
    (hguard :
      ∀ y z, w y z = false →
        dx (target kind) y z = false) :
    DependsOnBool w := by
  apply Classical.byContradiction
  intro hdep
  have hind : ∀ z, w false z = w true z := by
    intro z
    apply Classical.byContradiction
    intro hne
    exact hdep ⟨z, hne⟩
  rcases hzero with ⟨y, z, hyz⟩
  have hw0 : w false z = false := by
    cases y
    · exact hyz
    · rw [hind z]
      exact hyz
  have hw1 : w true z = false := by
    rw [← hind z]
    exact hw0
  exact target_dx_not_both_false kind z
    ⟨hguard false z hw0, hguard true z hw1⟩

theorem blocker_y_depends_on_x
    {Z : Type} (kind : Z → SliceKind)
    (w : Bool → Z → Bool)
    (hzero : ∃ x z, w x z = false)
    (hguard :
      ∀ x z, w x z = false →
        dy (target kind) x z = false) :
    DependsOnBool w := by
  apply Classical.byContradiction
  intro hdep
  have hind : ∀ z, w false z = w true z := by
    intro z
    apply Classical.byContradiction
    intro hne
    exact hdep ⟨z, hne⟩
  rcases hzero with ⟨x, z, hxz⟩
  have hw0 : w false z = false := by
    cases x
    · exact hxz
    · rw [hind z]
      exact hxz
  have hw1 : w true z = false := by
    rw [← hind z]
    exact hw0
  exact target_dy_not_both_false kind z
    ⟨hguard false z hw0, hguard true z hw1⟩

def pairLin (ax ay off x y : Bool) : Bool :=
  xor off (xor (ax && x) (ay && y))

def PairAffineGateForm {Z : Type}
    (m : Bool → Bool → Z → Bool) : Prop :=
  ∃ (h : Bool → Bool → Bool) (ax ay bx by_ : Bool) (u₀ v₀ : Z → Bool),
    ∀ x y z,
      m x y z =
        h (pairLin ax ay (u₀ z) x y)
          (pairLin bx by_ (v₀ z) x y)

def det2 (ax ay bx by_ : Bool) : Bool :=
  xor (ax && by_) (ay && bx)

def tableParity (h : Bool → Bool → Bool) : Bool :=
  xor
    (xor (h false false) (h true false))
    (xor (h false true) (h true true))

theorem pair_affine_gate_dxy_constant
    {Z : Type} {m : Bool → Bool → Z → Bool}
    (hm : PairAffineGateForm m) :
    ∃ c : Bool, ∀ z, dxy m z = c := by
  rcases hm with ⟨h, ax, ay, bx, by_, u₀, v₀, hm⟩
  obtain ⟨c,a,b,d,form⟩ := KnuthBits.anf h
  -- Only the mixed term survives two differences. Its coefficient is
  -- multiplied by the determinant of the two input directions.
  refine ⟨d && det2 ax ay bx by_,fun z => ?_⟩
  have step (u v) :
      xor (h u v) (h (xor u ax) (xor v bx)) =
        xor (xor (a && ax) (xor (b && bx) (d && ax && bx)))
          (d && xor (u && bx) (v && ax)) := by
    simp only [form]
    bool_ring
  have move (p q r t) : pairLin p q r true t = xor (pairLin p q r false t) p := by
    simp only [pairLin]
    bool_ring
  unfold dxy dx
  simp only [hm,move,step]
  simp only [pairLin,det2]
  bool_ring

theorem bool_map_xor_preserved
    (H : Bool → Bool)
    (hne : H false ≠ H true)
    (a b : Bool) :
    xor (H a) (H b) = xor a b := by
  have e (x : Bool) : H x = xor x (H false) := by
    cases x
    · exact (Bool.false_xor _).symm
    · rw [Bool.true_xor, Bool.eq_not_of_ne hne.symm]
  rw [e a, e b]
  bool_ring

theorem dominator_preserves_dxy
    {Z : Type}
    (kind : Z → SliceKind)
    (m : Bool → Bool → Z → Bool)
    (H : Bool → Z → Bool)
    (hfactor :
      ∀ x y z, target kind x y z = H (m x y z) z) :
    ∀ z, dxy m z = dxy (target kind) z := by
  intro z
  have hH : H false z ≠ H true z := by
    intro heq
    rcases target_pair_nonconstant kind z with
      ⟨x₀, y₀, x₁, y₁, hneq⟩
    apply hneq
    rw [hfactor x₀ y₀ z, hfactor x₁ y₁ z]
    cases hm0 : m x₀ y₀ z <;>
      cases hm1 : m x₁ y₁ z <;>
      simp_all
  have hdx (y : Bool) :
      dx (target kind) y z = dx m y z := by
    simp only [dx]
    rw [hfactor false y z, hfactor true y z]
    exact bool_map_xor_preserved (fun b => H b z) hH
      (m false y z) (m true y z)
  simp only [dxy]
  rw [hdx false, hdx true]

structure TwoBadData {Z : Type} (kind : Z → SliceKind) where
  wx : Bool → Z → Bool
  wy : Bool → Z → Bool
  wx_has_zero : ∃ y z, wx y z = false
  wy_has_zero : ∃ x z, wy x z = false
  wx_blocks :
    ∀ y z, wx y z = false →
      dx (target kind) y z = false
  wy_blocks :
    ∀ x z, wy x z = false →
      dy (target kind) x z = false
  tx : Nat
  ty : Nat
  y_before_x :
    DependsOnBool wx → ty ≤ tx
  x_before_y :
    DependsOnBool wy → tx ≤ ty
  common_gate :
    tx = ty →
      ∃ (m : Bool → Bool → Z → Bool)
        (H : Bool → Z → Bool),
        (∀ x y z, target kind x y z = H (m x y z) z) ∧
      PairAffineGateForm m

theorem two_bad_impossible
    {Z : Type}
    (kind : Z → SliceKind)
    {zL zM : Z}
    (hL : kind zL = .left)
    (hM : kind zM = .middle)
    (D : TwoBadData kind) :
    False := by
  have hdxdep : DependsOnBool D.wx :=
    blocker_x_depends_on_y kind D.wx D.wx_has_zero D.wx_blocks
  have hdydep : DependsOnBool D.wy :=
    blocker_y_depends_on_x kind D.wy D.wy_has_zero D.wy_blocks
  have htx : D.ty ≤ D.tx := D.y_before_x hdxdep
  have hty : D.tx ≤ D.ty := D.x_before_y hdydep
  have heq : D.tx = D.ty := Nat.le_antisymm hty htx
  rcases D.common_gate heq with ⟨m, H, hfactor, hform⟩
  rcases pair_affine_gate_dxy_constant hform with ⟨c, hc⟩
  have hpres := dominator_preserves_dxy kind m H hfactor
  have htarget_const : ∀ z, dxy (target kind) z = c := by
    intro z
    rw [← hpres z]
    exact hc z
  apply target_dxy_nonconstant kind hL hM
  rw [htarget_const zL, htarget_const zM]

/-- Syntactic dependence of a wire on one primary input. -/
inductive SynDepends (c : Circuit) (i : Nat) : Wire → Prop
  | inp : SynDepends c i (.inp i)
  | gate_l (p : Nat) :
      SynDepends c i (c.getD p GATE_DEFAULT).lhs →
      SynDepends c i (.gate p)
  | gate_r (p : Nat) :
      SynDepends c i (c.getD p GATE_DEFAULT).rhs →
      SynDepends c i (.gate p)

/-- The recorded value of gate `p` in the already evaluated circuit. -/
def gateValue (c : Circuit) (x : Nat → Bool) (p : Nat) : Bool :=
  (runCircuitAux x [] c).getD p false

def computedWire
    (c : Circuit) (x : Nat → Bool) (w : Wire) : Bool :=
  getWire x (runCircuitAux x [] c) w

theorem gateValue_eq_getWire
    (c : Circuit) (x : Nat → Bool) (p : Nat) :
    gateValue c x p =
      getWire x (runCircuitAux x [] c) (Wire.gate p) := by
  rfl

theorem computedWire_gate
    (c : Circuit) (x : Nat → Bool) (p : Nat) :
    computedWire c x (.gate p) = gateValue c x p := by
  rfl

structure PairView {Z : Type} (c : Circuit) (i j : Nat)
    (kind : Z → SliceKind) where
  embed : Bool → Bool → Z → Nat → Bool
  at_i : ∀ x y z, embed x y z i = x
  at_j : ∀ x y z, embed x y z j = y
  off_pair :
    ∀ x y x' y' z k,
      k ≠ i → k ≠ j → embed x y z k = embed x' y' z k
  computes :
    ∀ x y z, circuitOutput c (embed x y z) = target kind x y z
  complete :
    ∀ a : Nat → Bool, ∃ z : Z,
      ∀ k, k ≠ i → k ≠ j →
        embed (a i) (a j) z k = a k

inductive PrivateXorPath (c : Circuit) (i : Nat) : Wire → Prop
  | input : PrivateXorPath c i (.inp i)
  | gate_l (p : Nat) (b : Bool)
      (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b)
      (hprivate : gateOutDeg c p = 1)
      (hpath : PrivateXorPath c i (c.getD p GATE_DEFAULT).lhs) :
      PrivateXorPath c i (.gate p)
  | gate_r (p : Nat) (b : Bool)
      (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.xorLike b)
      (hprivate : gateOutDeg c p = 1)
      (hpath : PrivateXorPath c i (c.getD p GATE_DEFAULT).rhs) :
      PrivateXorPath c i (.gate p)

structure PrivateXorInto (c : Circuit) (i p : Nat) where
  carrier : Wire
  carrier_path : PrivateXorPath c i carrier
  carrier_operand :
    (c.getD p GATE_DEFAULT).lhs = carrier ∨
    (c.getD p GATE_DEFAULT).rhs = carrier
  input_deg1 : inpOutDeg c i = 1

structure BadWitness (c : Circuit) (i : Nat) where
  first : Nat
  first_lt : first < c.length
  prefixPath : PrivateXorInto c i first
  first_nonlinear :
    ∃ a b cc, (c.getD first GATE_DEFAULT).fn = GateFn.andLike a b cc
  first_min :
    ∀ q, q < c.length →
      (∃ a b cc, (c.getD q GATE_DEFAULT).fn = GateFn.andLike a b cc) →
      SynDepends c i (.gate q) → first ≤ q
  blocker : Wire
  blocker_operand :
    ((c.getD first GATE_DEFAULT).lhs = prefixPath.carrier ∧
     (c.getD first GATE_DEFAULT).rhs = blocker) ∨
    ((c.getD first GATE_DEFAULT).rhs = prefixPath.carrier ∧
     (c.getD first GATE_DEFAULT).lhs = blocker)
  blocker_no_self : ¬ SynDepends c i blocker
  blockValue : Bool
  block_kills :
    ∀ _ b : Bool, b = blockValue →
      (if (c.getD first GATE_DEFAULT).lhs = prefixPath.carrier then
         evalGate (c.getD first GATE_DEFAULT).fn false b =
           evalGate (c.getD first GATE_DEFAULT).fn true b
       else
         evalGate (c.getD first GATE_DEFAULT).fn b false =
           evalGate (c.getD first GATE_DEFAULT).fn b true)
  blocker_attains :
    ∃ x : Nat → Bool, computedWire c x blocker = blockValue

def blockerFun
    (c : Circuit)
    {i j : Nat}
    {Z : Type}
    {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (B : BadWitness c i) : Bool → Z → Bool :=
    fun y z =>
      xor
        (computedWire c (V.embed false y z) B.blocker)
        B.blockValue

theorem blockerFun_eq_false_iff
    (c : Circuit)
    {i j : Nat}
    {Z : Type}
    {kind : Z → SliceKind}
    (V : PairView c i j kind)
    (B : BadWitness c i)
    (y : Bool) (z : Z) :
    blockerFun c V B y z = false ↔
      computedWire c (V.embed false y z) B.blocker =
        B.blockValue := by
  cases hval : computedWire c (V.embed false y z) B.blocker <;>
    cases hb : B.blockValue <;>
    simp [blockerFun, hval, hb]

def consumersOfGate (c : Circuit) (p : Nat) : List Nat :=
  (List.range c.length).filter
    (fun q => refsGateB (c.getD q GATE_DEFAULT) p)

theorem mem_unique_of_length_one
    {α : Type} (xs : List α) (hlen : xs.length = 1)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  cases xs with
  | nil => simp at hlen
  | cons x xs =>
      cases xs with
      | nil =>
          have hax : a = x := by simpa using ha
          have hbx : b = x := by simpa using hb
          exact hax.trans hbx.symm
      | cons y ys => simp at hlen

theorem mem_consumersOfGate_iff
    (c : Circuit) (p q : Nat) :
    q ∈ consumersOfGate c p ↔
      q < c.length ∧ refsGateB (c.getD q GATE_DEFAULT) p = true := by
  simp [consumersOfGate]

theorem mem_consumersOfInp_iff
    (c : Circuit) (i q : Nat) :
    q ∈ consumersOfInp c i ↔
      q < c.length ∧ refsInpB (c.getD q GATE_DEFAULT) i = true := by
  simp [consumersOfInp]

theorem refsGateB_true_of_reads
    (gd : GateDef) (p : Nat)
    (h : gd.lhs = Wire.gate p ∨ gd.rhs = Wire.gate p) :
    refsGateB gd p = true := by
  rcases h with h | h <;> simp [refsGateB, h]

theorem refsInpB_true_of_reads
    (gd : GateDef) (i : Nat)
    (h : gd.lhs = Wire.inp i ∨ gd.rhs = Wire.inp i) :
    refsInpB gd i = true := by
  rcases h with h | h <;> simp [refsInpB, h]

theorem gate_reader_unique_of_outDeg_one
    (c : Circuit) (p r s : Nat)
    (hdeg : gateOutDeg c p = 1)
    (hrlt : r < c.length) (hslt : s < c.length)
    (hr : (c.getD r GATE_DEFAULT).lhs = Wire.gate p ∨
          (c.getD r GATE_DEFAULT).rhs = Wire.gate p)
    (hs : (c.getD s GATE_DEFAULT).lhs = Wire.gate p ∨
          (c.getD s GATE_DEFAULT).rhs = Wire.gate p) :
    r = s := by
  have hlen : (consumersOfGate c p).length = 1 := by
    simpa [consumersOfGate, gateOutDeg] using hdeg
  exact mem_unique_of_length_one (consumersOfGate c p) hlen
    ((mem_consumersOfGate_iff c p r).2
      ⟨hrlt, refsGateB_true_of_reads _ _ hr⟩)
    ((mem_consumersOfGate_iff c p s).2
      ⟨hslt, refsGateB_true_of_reads _ _ hs⟩)

theorem inp_reader_unique_of_outDeg_one
    (c : Circuit) (i r s : Nat)
    (hdeg : inpOutDeg c i = 1)
    (hrlt : r < c.length) (hslt : s < c.length)
    (hr : (c.getD r GATE_DEFAULT).lhs = Wire.inp i ∨
          (c.getD r GATE_DEFAULT).rhs = Wire.inp i)
    (hs : (c.getD s GATE_DEFAULT).lhs = Wire.inp i ∨
          (c.getD s GATE_DEFAULT).rhs = Wire.inp i) :
    r = s := by
  have hlen : (consumersOfInp c i).length = 1 := by
    simpa [consumersOfInp, inpOutDeg] using hdeg
  exact mem_unique_of_length_one (consumersOfInp c i) hlen
    ((mem_consumersOfInp_iff c i r).2
      ⟨hrlt, refsInpB_true_of_reads _ _ hr⟩)
    ((mem_consumersOfInp_iff c i s).2
      ⟨hslt, refsInpB_true_of_reads _ _ hs⟩)

end R1Star
