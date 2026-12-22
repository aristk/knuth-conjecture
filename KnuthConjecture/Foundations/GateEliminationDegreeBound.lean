import KnuthConjecture.Foundations.GateEliminationFunctional
import KnuthConjecture.Foundations.GateEliminationWeakDegree

/-- Update `x` at coordinate `y` to `b`, leaving everything else
    unchanged. -/
def updAt (x : Nat → Bool) (y : Nat) (b : Bool) : Nat → Bool :=
  fun k => if k = y then b else x k

/-- Drop ALL occurrences of `y` from a term (robust to duplicate
    entries within a single term, unlike `List.erase` which only
    removes one -- our `HasDegLE` terms have no NoDup guarantee). -/
def dropVar (t : List Nat) (y : Nat) : List Nat := t.filter (fun i => !decide (i = y))

theorem dropVar_not_mem (t : List Nat) (y : Nat) : y ∉ dropVar t y := by
  unfold dropVar; intro h; have := (List.mem_filter.mp h).2; simp at this

theorem dropVar_length_le (t : List Nat) (y : Nat) (h : y ∈ t) :
    (dropVar t y).length ≤ t.length - 1 := by
  induction t with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.mem_cons] at h
    unfold dropVar at *
    simp only [List.filter_cons]
    by_cases hay : a = y
    · subst hay
      simp only [decide_true, Bool.not_true]
      have hle : (rest.filter (fun i => !decide (i = a))).length ≤ rest.length :=
        List.length_filter_le _ _
      simpa using hle
    · simp only [hay, decide_false, Bool.not_false, ite_true, List.length_cons]
      rcases h with h | h
      · exact absurd h.symm hay
      · have hih := ih h
        have hpos : rest.length ≥ 1 := List.length_pos_of_mem h
        omega

theorem all_filter_eq_of_true (l : List Nat) (a : Nat) (f : Nat → Bool) (ha : f a = true) :
    l.all f = (l.filter (fun i => !decide (i = a))).all f := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.filter_cons, List.all_cons]
    by_cases hba : b = a
    · subst hba
      simp only [decide_true, Bool.not_true, ha, Bool.true_and]
      exact ih
    · simp only [hba, decide_false, Bool.not_false, ite_true, List.all_cons]
      rw [ih]

/-- If `y`'s own value under `f` is `true`, dropping `y` from a term
    doesn't change whether the whole term's conjunction holds. -/
theorem all_eq_of_mem_dropVar (t : List Nat) (y : Nat) (f : Nat → Bool) (hfy : f y = true) :
    t.all f = (dropVar t y).all f := by
  unfold dropVar; exact all_filter_eq_of_true t y f hfy

theorem all_eq_updAt_of_not_mem (t : List Nat) (y : Nat) (b : Bool) (x : Nat → Bool) (h : y ∉ t) :
    (t.all fun i => updAt x y b i) = t.all fun i => x i := by
  induction t with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.all_cons, ih h.2]
    congr 1
    simp [updAt, Ne.symm h.1]

theorem all_updAt_true_eq_dropVar (t : List Nat) (y : Nat) (x : Nat → Bool) :
    (t.all fun i => updAt x y true i) = (dropVar t y).all fun i => x i := by
  rw [all_eq_of_mem_dropVar t y (updAt x y true) (by simp [updAt])]
  exact all_eq_updAt_of_not_mem (dropVar t y) y true x (dropVar_not_mem t y)

theorem all_eq_false_of_mem_false (t : List Nat) (y : Nat) (f : Nat → Bool) (hy : y ∈ t) (hfy : f y = false) :
    t.all f = false := by
  induction t with
  | nil => simp at hy
  | cons a rest ih =>
    simp only [List.mem_cons] at hy
    simp only [List.all_cons]
    rcases hy with rfl | hy
    · simp [hfy]
    · simp [ih hy]

/-- Fixing `y := false` drops every `y`-containing term entirely (its
    conjunction becomes `false`, contributing nothing to the XOR). -/
theorem foldr_xor_updAt_false (terms : List (List Nat)) (y : Nat) (x : Nat → Bool) :
    List.foldr (fun t acc => xor (t.all fun i => updAt x y false i) acc) false terms
      = List.foldr (fun t acc => xor (t.all fun i => x i) acc) false
          (terms.filter (fun t => ! decide (y ∈ t))) := by
  induction terms with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons, List.filter_cons]
    by_cases hay : y ∈ a
    · have haval : (a.all fun i => updAt x y false i) = false :=
        all_eq_false_of_mem_false a y (updAt x y false) hay (by simp [updAt])
      simp [hay, haval, ih]
    · simp only [hay, decide_false, Bool.not_false, ite_true, List.foldr_cons,
        all_eq_updAt_of_not_mem a y false x hay, ih]

/-- **The key cancellation.** `P(x,y=1) ⊕ P(x,y=0)` -- the "B" part of
    `P(x,y) = A(x) ⊕ y·B(x)` -- equals exactly the sum over `y`-containing
    terms, with `y` dropped: the `y`-free part of `P` appears identically
    in both restrictions and cancels via XOR self-cancellation. -/
theorem foldr_xor_B (terms : List (List Nat)) (y : Nat) (x : Nat → Bool) :
    xor (List.foldr (fun t acc => xor (t.all fun i => updAt x y true i) acc) false terms)
        (List.foldr (fun t acc => xor (t.all fun i => updAt x y false i) acc) false terms)
      = List.foldr (fun t acc => xor (t.all fun i => x i) acc) false
          ((terms.filter (fun t => decide (y ∈ t))).map (fun t => dropVar t y)) := by
  induction terms with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons]
    by_cases hay : y ∈ a
    · have hfalse : (a.all fun i => updAt x y false i) = false :=
        all_eq_false_of_mem_false a y (updAt x y false) hay (by simp [updAt])
      have htrue : (a.all fun i => updAt x y true i) = (dropVar a y).all fun i => x i :=
        all_updAt_true_eq_dropVar a y x
      simp only [List.filter_cons, hay, decide_true, ite_true, List.map_cons, List.foldr_cons]
      rw [hfalse, htrue, ← ih]
      generalize (List.foldr (fun t acc => xor (t.all fun i => updAt x y true i) acc) false rest) = R1
      generalize (List.foldr (fun t acc => xor (t.all fun i => updAt x y false i) acc) false rest) = R2
      generalize ((dropVar a y).all fun i => x i) = D
      cases D <;> cases R1 <;> cases R2 <;> simp
    · have heqtrue : (a.all fun i => updAt x y true i) = a.all fun i => x i :=
        all_eq_updAt_of_not_mem a y true x hay
      have heqfalse : (a.all fun i => updAt x y false i) = a.all fun i => x i :=
        all_eq_updAt_of_not_mem a y false x hay
      have hfilt : (a :: rest).filter (fun t => decide (y ∈ t)) = rest.filter (fun t => decide (y ∈ t)) := by
        simp [hay]
      rw [hfilt, heqtrue, heqfalse, ← ih]
      generalize (List.foldr (fun t acc => xor (t.all fun i => updAt x y true i) acc) false rest) = R1
      generalize (List.foldr (fun t acc => xor (t.all fun i => updAt x y false i) acc) false rest) = R2
      generalize (a.all fun i => x i) = A
      cases A <;> cases R1 <;> cases R2 <;> simp

theorem HasDegLE_restrict_false (P : (Nat → Bool) → Bool) (d : Nat) (hP : HasDegLE P d) (y : Nat) :
    HasDegLE (fun x => P (updAt x y false)) d := by
  obtain ⟨terms, hlen, heval⟩ := hP
  refine ⟨terms.filter (fun t => ! decide (y ∈ t)), fun t ht => hlen t (List.mem_filter.mp ht).1, fun x => ?_⟩
  show P (updAt x y false) = _
  rw [heval, foldr_xor_updAt_false]

/-- `B(x) := P(x,y=1) ⊕ P(x,y=0)` has degree `≤ d-1` -- SHARPER than
    the naive `≤ d` a black-box `hasDegLE_xor` combination would give;
    the sharper bound comes from the explicit `y`-containing-terms
    construction (`foldr_xor_B`), not from bounding the two halves
    independently. -/
theorem HasDegLE_B (P : (Nat → Bool) → Bool) (d : Nat) (hP : HasDegLE P d) (y : Nat) :
    HasDegLE (fun x => xor (P (updAt x y true)) (P (updAt x y false))) (d - 1) := by
  obtain ⟨terms, hlen, heval⟩ := hP
  refine ⟨(terms.filter (fun t => decide (y ∈ t))).map (fun t => dropVar t y), ?_, fun x => ?_⟩
  · intro t ht
    obtain ⟨t0, ht0, heq⟩ := List.mem_map.mp ht
    have ht0' := (List.mem_filter.mp ht0)
    have hy0 : y ∈ t0 := by simpa using ht0'.2
    have hlent0 : t0.length ≤ d := hlen t0 ht0'.1
    have := dropVar_length_le t0 y hy0
    rw [← heq]
    omega
  · show xor (P (updAt x y true)) (P (updAt x y false)) = _
    rw [heval, heval, foldr_xor_B]

/-- **Core substitution lemma.** Substituting a degree-`dQ` function `Q`
    for a fresh coordinate `y` in a degree-`d` function `P` gives degree
    `≤ max d (dQ + (d-1))` -- NOT `d + dQ` (the naive, exponential-per-
    substitution bound). Multilinearity of `y` (appears to degree ≤1 in
    `P`, a FREE property of any Boolean-valued function) means the
    substitution costs only `dQ - 1` net, not `dQ`. -/
theorem HasDegLE_subst (P Q : (Nat → Bool) → Bool) (y d dQ : Nat)
    (hP : HasDegLE P d) (hQ : HasDegLE Q dQ) :
    HasDegLE (fun x => P (updAt x y (Q x))) (max d (dQ + (d - 1))) := by
  have hA : HasDegLE (fun x => P (updAt x y false)) d := HasDegLE_restrict_false P d hP y
  have hB : HasDegLE (fun x => xor (P (updAt x y true)) (P (updAt x y false))) (d - 1) :=
    HasDegLE_B P d hP y
  have hAB : HasDegLE (fun x => and (Q x) (xor (P (updAt x y true)) (P (updAt x y false)))) (dQ + (d - 1)) :=
    hasDegLE_and hQ hB
  have hfinal := hasDegLE_xor hA hAB
  have heq : (fun x => xor (P (updAt x y false)) (and (Q x) (xor (P (updAt x y true)) (P (updAt x y false)))))
      = (fun x => P (updAt x y (Q x))) := by
    funext x
    cases hqx : Q x with
    | false => simp
    | true => simp; cases (P (updAt x y true)) <;> cases (P (updAt x y false)) <;> simp
  rwa [heq] at hfinal

theorem getD_map {α β : Type} (l : List α) (g : α → β) (d : α) (i : Nat) :
    (l.map g).getD i (g d) = g (l.getD i d) := by
  induction l generalizing i with
  | nil => simp
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i => simp

theorem getD_mem {α : Type} (l : List α) (d : α) (i : Nat) (h : i < l.length) :
    l.getD i d ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < rest.length := by simpa using h
      simp only [List.getD_cons_succ]
      exact List.mem_cons_of_mem a (ih i hi)

/-- Every wire computed within an all-XOR (zero AND-gate) prefix has
    degree ≤ 1 -- reuses `circuitFn_degLE` (`GateEliminationWeakDegree.
    lean`) applied to the PREFIX `c.take p0` alone (`Acount` there is 0
    by hypothesis, collapsing `B * 2^0` to `B = 1`). -/
theorem prefix_degLE_one (c : Circuit) (p0 : Nat) (hp0 : p0 ≤ c.length)
    (hpre : Acount (c.take p0) = 0) (k : Nat) (hk : k < p0) :
    HasDegLE (fun x => (runCircuitAux x [] c).getD k false) 1 := by
  have hklen : k < (c.take p0).length := by rw [List.length_take]; omega
  have h1 : ∀ x, (runCircuitAux x [] c).getD k false = (runCircuitAux x [] (c.take p0)).getD k false := by
    intro x
    rw [← runCircuitAux_take x c p0 hp0]
    exact (getD_take_eq (runCircuitAux x [] c) p0 k hk).symm
  have h2 : ∀ x, (runCircuitAux x [] (c.take p0)).getD k false
      = (circuitFn [] (c.take p0)).getD k (fun _ => false) x := by
    intro x
    rw [← circuitFn_agrees x [] [] rfl (by intro i; simp) (c.take p0)]
    exact getD_map (circuitFn [] (c.take p0)) (fun f => f x) (fun _ => false) k
  have hmem : (circuitFn [] (c.take p0)).getD k (fun _ => false) ∈ circuitFn [] (c.take p0) :=
    getD_mem (circuitFn [] (c.take p0)) (fun _ => false) k (by rw [circuitFn_length]; exact hklen)
  have hdeg := circuitFn_degLE (c.take p0) [] 1 (Nat.le_refl 1)
    (by intro i; simp only [List.getD_nil]; exact hasDegLE_mono (hasDegLE_const false) (by omega)) _ hmem
  rw [hpre] at hdeg
  simp only [Nat.pow_zero, Nat.mul_one] at hdeg
  obtain ⟨terms, hlen, heval⟩ := hdeg
  refine ⟨terms, hlen, fun x => ?_⟩
  show (runCircuitAux x [] c).getD k false = _
  rw [h1 x, h2 x]
  exact heval x

/-- **Existence of the first AND-gate.** Given `Acount c > 0`, finds a
    position `p0` that IS an `andLike` gate, with everything strictly
    before it (`c.take p0`) pure XOR (`Acount = 0`) -- by induction on
    `c`, skipping over `xorLike` gates until the first `andLike` one. -/
theorem exists_first_and_gate (c : Circuit) (hA : Acount c > 0) :
    ∃ (p0 : Nat) (h : p0 < c.length),
      (∃ a b cc, (c.get ⟨p0, h⟩).fn = GateFn.andLike a b cc) ∧ Acount (c.take p0) = 0 := by
  induction c with
  | nil => simp [Acount] at hA
  | cons gd rest ih =>
    cases hfn : gd.fn with
    | andLike a b cc =>
      refine ⟨0, by simp, ⟨a, b, cc, ?_⟩, ?_⟩
      · simpa using hfn
      · rfl
    | xorLike a =>
      have hAcount : Acount (gd :: rest) = Acount rest := by
        unfold Acount
        simp [hfn]
      rw [hAcount] at hA
      obtain ⟨p0', h', ⟨a', b', cc', hget'⟩, htake'⟩ := ih hA
      refine ⟨p0' + 1, by simpa using h', ⟨a', b', cc', ?_⟩, ?_⟩
      · simpa using hget'
      · rw [List.take_succ_cons]
        unfold Acount at htake' ⊢
        simp [hfn, htake']

/-- The largest input index a wire can reference (0 for non-`inp` wires). -/
def wireMaxInp : Wire → Nat
  | .inp i => i
  | _ => 0

/-- The largest input index referenced ANYWHERE in a circuit (0 if none) --
    `maxInp c + 1` is then guaranteed genuinely fresh. -/
def maxInp (c : Circuit) : Nat :=
  (c.map (fun gd => max (wireMaxInp gd.lhs) (wireMaxInp gd.rhs))).foldr max 0

theorem noInpRef_of_gt_maxInp (c : Circuit) (FRESH : Nat) (h : maxInp c < FRESH) :
    ∀ gd ∈ c, gd.lhs ≠ Wire.inp FRESH ∧ gd.rhs ≠ Wire.inp FRESH := by
  induction c with
  | nil => simp
  | cons gd0 rest ih =>
    intro gd hgd
    unfold maxInp at h
    simp only [List.map_cons, List.foldr_cons] at h
    have hlt : maxInp rest < FRESH := by unfold maxInp; omega
    rcases List.mem_cons.mp hgd with rfl | hmem
    · constructor
      · intro heq; rw [heq] at h; simp [wireMaxInp] at h; omega
      · intro heq; rw [heq] at h; simp [wireMaxInp] at h; omega
    · exact ih hlt gd hmem

/-- A circuit's computation is independent of any coordinate it never
    references -- structural induction mirroring `fixInput_indep_of_i`'s
    proof pattern. -/
theorem runCircuitAux_indep_of_noInpRef (c : Circuit) (FRESH : Nat)
    (hnr : ∀ gd ∈ c, gd.lhs ≠ Wire.inp FRESH ∧ gd.rhs ≠ Wire.inp FRESH)
    (x : Nat → Bool) (v : Bool) (prior : List Bool) :
    runCircuitAux x prior c = runCircuitAux (updAt x FRESH v) prior c := by
  induction c generalizing prior with
  | nil => rfl
  | cons gd rest ih =>
    have hgd := hnr gd List.mem_cons_self
    have hrest : ∀ gd' ∈ rest, gd'.lhs ≠ Wire.inp FRESH ∧ gd'.rhs ≠ Wire.inp FRESH :=
      fun gd' hgd' => hnr gd' (List.mem_cons_of_mem gd hgd')
    have hw : ∀ w : Wire, w ≠ Wire.inp FRESH → getWire x prior w = getWire (updAt x FRESH v) prior w := by
      intro w hw
      cases w with
      | inp j =>
        have : j ≠ FRESH := fun heq => hw (by rw [heq])
        simp [getWire, updAt, this]
      | gate k => rfl
      | const b => rfl
    have hval : evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) =
        evalGate gd.fn (getWire (updAt x FRESH v) prior gd.lhs) (getWire (updAt x FRESH v) prior gd.rhs) := by
      rw [hw gd.lhs hgd.1, hw gd.rhs hgd.2]
    show evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs) ::
        runCircuitAux x (prior ++ [evalGate gd.fn (getWire x prior gd.lhs) (getWire x prior gd.rhs)]) rest =
      evalGate gd.fn (getWire (updAt x FRESH v) prior gd.lhs) (getWire (updAt x FRESH v) prior gd.rhs) ::
        runCircuitAux (updAt x FRESH v)
          (prior ++ [evalGate gd.fn (getWire (updAt x FRESH v) prior gd.lhs) (getWire (updAt x FRESH v) prior gd.rhs)]) rest
    rw [hval]
    exact congrArg _ (ih hrest _)

/-- **The connection.** The original circuit's output equals the
    (rewired-and-deleted) reduced circuit's output, with the fresh
    coordinate `FRESH` set to `Q x` -- gate `p0`'s own value. This is
    exactly the shape `HasDegLE_subst` needs. -/
theorem circuitOutput_connect (c : Circuit) (hwf : WFFrom 0 c) (p0 : Nat) (hp0 : p0 < c.length)
    (FRESH : Nat) (hnr : ∀ gd ∈ c, gd.lhs ≠ Wire.inp FRESH ∧ gd.rhs ≠ Wire.inp FRESH)
    (hlast : p0 + 1 < c.length) (x : Nat → Bool) :
    circuitOutput c x
      = circuitOutput (rewireAndDeleteGate p0 (Wire.inp FRESH) false c)
          (updAt x FRESH ((runCircuitAux x [] c).getD p0 false)) := by
  generalize hQdef : (runCircuitAux x [] c).getD p0 false = Q
  have hindep : runCircuitAux x [] c = runCircuitAux (updAt x FRESH Q) [] c :=
    runCircuitAux_indep_of_noInpRef c FRESH hnr x Q []
  have hz : ∀ k, Wire.inp FRESH = Wire.gate k → k ≤ p0 := by intro k h; cases h
  have hzne : (Wire.inp FRESH : Wire) ≠ Wire.gate p0 := by intro h; cases h
  have hval : (runCircuitAux (updAt x FRESH Q) [] c).getD p0 false
      = xor (getWire (updAt x FRESH Q) (runCircuitAux (updAt x FRESH Q) [] c) (Wire.inp FRESH)) false := by
    rw [← hindep, hQdef]
    show Q = xor (updAt x FRESH Q FRESH) false
    simp [updAt]
  have hcorrect := rewireAndDeleteGate_correct p0 (Wire.inp FRESH) false (updAt x FRESH Q) c hwf hp0 hz hzne hval
  have hlen : (runCircuitAux (updAt x FRESH Q) [] c).length = c.length := runCircuitAux_length _ _ _
  unfold circuitOutput
  rw [hindep, ← removeAt_getLastD_eq_of_ne_last (runCircuitAux (updAt x FRESH Q) [] c) false p0 (hlen ▸ hlast),
    ← hcorrect]

/-- Every wire an EARLY gate (position `< p0`, all pure-XOR) reads has
    degree ≤ 1. -/
theorem wire_degLE_one (c : Circuit) (_hwf : WFFrom 0 c) (p0 : Nat) (hp0 : p0 < c.length)
    (hpre : Acount (c.take p0) = 0) (w : Wire) (hwok : wireRefOk p0 w) :
    HasDegLE (fun x => getWire x (runCircuitAux x [] c) w) 1 := by
  cases w with
  | inp i => exact hasDegLE_inp i
  | gate k =>
    have hk : k < p0 := hwok
    show HasDegLE (fun x => (runCircuitAux x [] c).getD k false) 1
    exact prefix_degLE_one c p0 (by omega) hpre k hk
  | const b => exact hasDegLE_mono (hasDegLE_const b) (by omega)

/-- The first AND-gate's own value has degree ≤ 2 -- both its inputs
    have degree ≤1 (`wire_degLE_one`), combined via `evalGate_hasDegLE_and`. -/
theorem Q_degLE_two (c : Circuit) (hwf : WFFrom 0 c) (p0 : Nat) (hp0 : p0 < c.length)
    (hpre : Acount (c.take p0) = 0) (a b cc : Bool) (hfn : (c.get ⟨p0, hp0⟩).fn = GateFn.andLike a b cc) :
    HasDegLE (fun x => (runCircuitAux x [] c).getD p0 false) 2 := by
  obtain ⟨hlok, hrok⟩ := WFFrom_get 0 c hwf p0 hp0
  simp only [Nat.zero_add] at hlok hrok
  have hL := wire_degLE_one c hwf p0 hp0 hpre (c.get ⟨p0, hp0⟩).lhs hlok
  have hR := wire_degLE_one c hwf p0 hp0 hpre (c.get ⟨p0, hp0⟩).rhs hrok
  have hval : ∀ x, (runCircuitAux x [] c).getD p0 false =
      evalGate (c.get ⟨p0, hp0⟩).fn (getWire x (runCircuitAux x [] c) (c.get ⟨p0, hp0⟩).lhs)
        (getWire x (runCircuitAux x [] c) (c.get ⟨p0, hp0⟩).rhs) :=
    fun x => runCircuitAux_getD_self x c hwf p0 hp0
  have hE : HasDegLE (fun x => evalGate (c.get ⟨p0, hp0⟩).fn
      (getWire x (runCircuitAux x [] c) (c.get ⟨p0, hp0⟩).lhs)
      (getWire x (runCircuitAux x [] c) (c.get ⟨p0, hp0⟩).rhs)) 2 := by
    rw [hfn]
    exact evalGate_hasDegLE_and hL hR a b cc
  obtain ⟨terms, hlen, heval⟩ := hE
  refine ⟨terms, hlen, fun x => ?_⟩
  show (runCircuitAux x [] c).getD p0 false = _
  rw [hval x]
  exact heval x

theorem getLastD_eq_getD_last {α : Type} (l : List α) (d : α) (h : l ≠ []) :
    l.getLastD d = l.getD (l.length - 1) d := by
  have hpos : 0 < l.length := by cases l with
    | nil => exact absurd rfl h
    | cons a as => simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  cases l with
  | nil => exact absurd rfl h
  | cons a as =>
    show (a :: as).getLast _ = _
    rw [List.getLast_eq_getElem]
    simp

theorem weight_andLike_eq_two (a b c : Bool) : weight (GateFn.andLike a b c) = 2 := rfl

theorem Acount_rewireAndDeleteGate (c : Circuit) (p : Nat) (hp : p < c.length) (z : Wire) (s : Bool)
    (a b cc : Bool) (hfn : (c.get ⟨p, hp⟩).fn = GateFn.andLike a b cc) :
    Acount (rewireAndDeleteGate p z s c) + 1 = Acount c := by
  have hplen : p < (rewireCircuit p z s c).length := by rw [rewireCircuit_length]; exact hp
  have hmd := mu_deleteGate (rewireCircuit p z s c) p hplen
  have hmr := mu_rewireCircuit p z s c
  have hget : (rewireCircuit p z s c).get ⟨p, hplen⟩ = rewireGate p z s (c.get ⟨p, hp⟩) := by
    unfold rewireCircuit
    simp [List.get_eq_getElem, List.getElem_map]
  have hw : weight ((rewireCircuit p z s c).get ⟨p, hplen⟩).fn = 2 := by
    rw [hget, weight_rewireGate, hfn, weight_andLike_eq_two]
  rw [hw] at hmd
  rw [hmr] at hmd
  unfold rewireAndDeleteGate
  have hXA1 := Xcount_Acount_length (deleteGate p (rewireCircuit p z s c))
  have hXA2 := Xcount_Acount_length c
  have hmw1 := mu_eq_weighted (deleteGate p (rewireCircuit p z s c))
  have hmw2 := mu_eq_weighted c
  have hlen0 : (deleteGate p (rewireCircuit p z s c)).length = (rewireCircuit p z s c).length - 1 :=
    deleteGate_length p (rewireCircuit p z s c) hplen
  have hlen : (deleteGate p (rewireCircuit p z s c)).length = c.length - 1 := by
    rw [hlen0, rewireCircuit_length]
  omega

theorem circuitOutput_degLE (n : Nat) : ∀ (c : Circuit), Acount c = n → WFFrom 0 c →
    HasDegLE (circuitOutput c) (n + 1) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hAcount hwf
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have h1 := circuitOutput_hasDegLE c
      rw [hAcount] at h1
      simpa using h1
    · have hApos : Acount c > 0 := by omega
      obtain ⟨p0, hp0, ⟨a, b, cc, hfn⟩, hpre⟩ := exists_first_and_gate c hApos
      have hnr : ∀ gd ∈ c, gd.lhs ≠ Wire.inp (maxInp c + 1) ∧ gd.rhs ≠ Wire.inp (maxInp c + 1) :=
        noInpRef_of_gt_maxInp c (maxInp c + 1) (by omega)
      have hQdeg : HasDegLE (fun x => (runCircuitAux x [] c).getD p0 false) 2 :=
        Q_degLE_two c hwf p0 hp0 hpre a b cc hfn
      by_cases hlast : p0 + 1 < c.length
      · have hwf' : WFFrom 0 (rewireAndDeleteGate p0 (Wire.inp (maxInp c + 1)) false c) :=
          WFFrom_rewireAndDeleteGate p0 (Wire.inp (maxInp c + 1)) false c hp0 hwf
            (by intro k h; cases h) (by intro h; cases h)
        have hAred : Acount (rewireAndDeleteGate p0 (Wire.inp (maxInp c + 1)) false c) + 1 = Acount c :=
          Acount_rewireAndDeleteGate c p0 hp0 (Wire.inp (maxInp c + 1)) false a b cc hfn
        have hAred' : Acount (rewireAndDeleteGate p0 (Wire.inp (maxInp c + 1)) false c) = n - 1 := by
          rw [hAcount] at hAred; omega
        have hIH : HasDegLE (circuitOutput (rewireAndDeleteGate p0 (Wire.inp (maxInp c + 1)) false c)) (n - 1 + 1) :=
          ih (n - 1) (by omega) _ hAred' hwf'
        have hnm1 : n - 1 + 1 = n := by omega
        rw [hnm1] at hIH
        have hsubst := HasDegLE_subst (circuitOutput (rewireAndDeleteGate p0 (Wire.inp (maxInp c + 1)) false c))
          (fun x => (runCircuitAux x [] c).getD p0 false) (maxInp c + 1) n 2 hIH hQdeg
        have hmax : max n (2 + (n - 1)) = n + 1 := by omega
        rw [hmax] at hsubst
        have heq : circuitOutput c = fun x => circuitOutput (rewireAndDeleteGate p0 (Wire.inp (maxInp c + 1)) false c)
            (updAt x (maxInp c + 1) ((runCircuitAux x [] c).getD p0 false)) := by
          funext x
          exact circuitOutput_connect c hwf p0 hp0 (maxInp c + 1) hnr hlast x
        rw [heq]
        exact hsubst
      · have heq2 : p0 = c.length - 1 := by omega
        have hlastval : circuitOutput c = fun x => (runCircuitAux x [] c).getD p0 false := by
          funext x
          unfold circuitOutput
          have hnenil : runCircuitAux x [] c ≠ [] := by
            intro heq
            have hlen0 : (runCircuitAux x [] c).length = c.length := runCircuitAux_length _ _ _
            rw [heq] at hlen0
            simp at hlen0
            omega
          rw [getLastD_eq_getD_last _ _ hnenil, runCircuitAux_length, ← heq2]
        rw [hlastval]
        exact hasDegLE_mono hQdeg (by omega)
