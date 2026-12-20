import KnuthConjecture.Foundations.GateEliminationInduction

/-- `f` is expressible as XOR of terms, each an AND of at most `d`
    literals (an EXISTENTIAL ANF-style representation -- not the
    canonical/Möbius-coefficient notion of degree, but an upper bound on
    it: any valid such representation witnesses `deg(f) ≤ d`, since the
    true ANF is the UNIQUE minimal one and no representation can beat
    it). -/
def HasDegLE (f : (Nat → Bool) → Bool) (d : Nat) : Prop :=
  ∃ terms : List (List Nat), (∀ t ∈ terms, t.length ≤ d) ∧
    ∀ x, f x = terms.foldr (fun t acc => xor (t.all (fun i => x i)) acc) false

theorem hasDegLE_mono {f : (Nat → Bool) → Bool} {d d' : Nat} (h : HasDegLE f d) (hd : d ≤ d') :
    HasDegLE f d' := by
  obtain ⟨terms, hlen, heval⟩ := h
  exact ⟨terms, fun t ht => Nat.le_trans (hlen t ht) hd, heval⟩

theorem hasDegLE_const (b : Bool) : HasDegLE (fun _ => b) 0 := by
  cases b
  · exact ⟨[], by simp, by intro x; simp⟩
  · exact ⟨[[]], by simp, by intro x; simp⟩

theorem hasDegLE_inp (i : Nat) : HasDegLE (fun x => x i) 1 :=
  ⟨[[i]], by simp, by intro x; simp⟩

/-- `xor` of two foldr-xor-over-terms lists is foldr-xor over their
    concatenation (no dedup needed -- duplicate terms just cancel
    correctly via plain XOR associativity/commutativity). -/
theorem foldr_xor_append (tf tg : List (List Nat)) (g : List Nat → Bool) :
    xor (tf.foldr (fun t acc => xor (g t) acc) false) (tg.foldr (fun t acc => xor (g t) acc) false)
      = (tf ++ tg).foldr (fun t acc => xor (g t) acc) false := by
  induction tf with
  | nil => simp
  | cons a rest ih => simp only [List.cons_append, List.foldr_cons]; rw [← ih]; ac_rfl

theorem hasDegLE_xor {f g : (Nat → Bool) → Bool} {d1 d2 : Nat}
    (hf : HasDegLE f d1) (hg : HasDegLE g d2) : HasDegLE (fun x => xor (f x) (g x)) (max d1 d2) := by
  obtain ⟨tf, hlf, hef⟩ := hf
  obtain ⟨tg, hlg, heg⟩ := hg
  refine ⟨tf ++ tg, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact Nat.le_trans (hlf t h) (Nat.le_max_left d1 d2)
    · exact Nat.le_trans (hlg t h) (Nat.le_max_right d1 d2)
  · intro x
    show xor (f x) (g x) = _
    rw [hef, heg, foldr_xor_append]

theorem and_distrib_foldr_xor (a : Bool) (terms : List (List Nat)) (P : List Nat → Bool) :
    (a && terms.foldr (fun t acc => xor (P t) acc) false)
      = terms.foldr (fun t acc => xor (a && P t) acc) false := by
  induction terms with
  | nil => simp
  | cons h rest ih =>
    simp only [List.foldr_cons]
    rw [← ih]
    cases a <;> cases P h <;> cases rest.foldr (fun t acc => xor (P t) acc) false <;> simp

theorem foldr_xor_nested (tf tg : List (List Nat)) (x : Nat → Bool) :
    (tg.foldr (fun tgi acc => xor
        (tf.foldr (fun tfi acc2 => xor ((tfi ++ tgi).all (fun i => x i)) acc2) false) acc) false)
      = ((tg.flatMap (fun tgi => tf.map (fun tfi => tfi ++ tgi))).foldr
          (fun t acc => xor (t.all (fun i => x i)) acc) false) := by
  induction tg with
  | nil => simp
  | cons h rest ih =>
    simp only [List.foldr_cons, List.flatMap_cons]
    rw [ih, ← foldr_xor_append]
    congr 1
    rw [List.foldr_map]

theorem hasDegLE_and {f g : (Nat → Bool) → Bool} {d1 d2 : Nat}
    (hf : HasDegLE f d1) (hg : HasDegLE g d2) : HasDegLE (fun x => f x && g x) (d1 + d2) := by
  obtain ⟨tf, hlf, hef⟩ := hf
  obtain ⟨tg, hlg, heg⟩ := hg
  refine ⟨tg.flatMap (fun tgi => tf.map (fun tfi => tfi ++ tgi)), ?_, ?_⟩
  · intro t ht
    obtain ⟨tgi, htgi, htmap⟩ := List.mem_flatMap.mp ht
    obtain ⟨tfi, htfi, heq⟩ := List.mem_map.mp htmap
    subst heq
    simp only [List.length_append]
    exact Nat.add_le_add (hlf tfi htfi) (hlg tgi htgi)
  · intro x
    simp only []
    rw [hef, heg, and_distrib_foldr_xor]
    have step2 : ∀ tgi, (tf.foldr (fun t acc => xor (t.all (fun i => x i)) acc) false && tgi.all (fun i => x i))
        = tf.foldr (fun tfi acc2 => xor ((tfi ++ tgi).all (fun i => x i)) acc2) false := by
      intro tgi
      rw [Bool.and_comm, and_distrib_foldr_xor]
      congr 1
      funext tfi
      congr 1
      rw [List.all_append, Bool.and_comm]
    simp only [step2]
    exact foldr_xor_nested tf tg x

/-- Degree bound for one `xorLike` gate's own evaluation: takes the MAX
    of its two inputs' degree bounds (no growth). -/
theorem evalGate_hasDegLE_xor {X Y : (Nat → Bool) → Bool} {d1 d2 : Nat}
    (hX : HasDegLE X d1) (hY : HasDegLE Y d2) (a : Bool) :
    HasDegLE (fun x => evalGate (.xorLike a) (X x) (Y x)) (max d1 d2) := by
  simp only [evalGate]
  have h := hasDegLE_xor (hasDegLE_xor hX hY) (hasDegLE_const a)
  exact hasDegLE_mono h (by omega)

/-- Degree bound for one `andLike` gate's own evaluation: takes the SUM
    of its two inputs' degree bounds (doubles when `d1=d2`). -/
theorem evalGate_hasDegLE_and {X Y : (Nat → Bool) → Bool} {d1 d2 : Nat}
    (hX : HasDegLE X d1) (hY : HasDegLE Y d2) (a b c : Bool) :
    HasDegLE (fun x => evalGate (.andLike a b c) (X x) (Y x)) (d1 + d2) := by
  simp only [evalGate]
  have h1 := hasDegLE_xor hX (hasDegLE_const a)
  have h2 := hasDegLE_xor hY (hasDegLE_const b)
  have h := hasDegLE_xor (hasDegLE_and h1 h2) (hasDegLE_const c)
  exact hasDegLE_mono h (by omega)

/-- `getWire`, at the function level: `prior` is a list of FUNCTIONS
    (rather than `runCircuitAux`'s concrete `List Bool`, computed for
    one specific `x`), so this can be reasoned about uniformly across
    ALL `x` at once. -/
def getWireFn (prior : List ((Nat → Bool) → Bool)) : Wire → (Nat → Bool) → Bool
  | .inp i => fun x => x i
  | .gate i => prior.getD i (fun _ => false)
  | .const b => fun _ => b

/-- `runCircuitAux`, mirrored at the function level. -/
def circuitFn : List ((Nat → Bool) → Bool) → Circuit → List ((Nat → Bool) → Bool)
  | _, [] => []
  | prior, gd :: rest =>
      let vf : (Nat → Bool) → Bool := fun x => evalGate gd.fn (getWireFn prior gd.lhs x) (getWireFn prior gd.rhs x)
      vf :: circuitFn (prior ++ [vf]) rest

/-- Local specialized copies of `GateEliminationDeletion.lean`'s
    `getD_append_lt`/`getD_append_eq` (there monomorphic to `List Bool`),
    generalized to any type -- needed here for `List ((Nat → Bool) → Bool)`. -/
theorem getDFn_append_lt {α : Type} (l : List α) (v d : α) (i : Nat) (h : i < l.length) :
    (l ++ [v]).getD i d = l.getD i d := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih i (by omega)

theorem getDFn_append_eq {α : Type} (l : List α) (v d : α) :
    (l ++ [v]).getD l.length d = v := by
  induction l with
  | nil => simp
  | cons a l _ih => simp

theorem getDFn_ge {α : Type} (l : List α) (i : Nat) (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      simp only [List.length_cons] at h
      simp only [List.getD_cons_succ]
      exact ih i (by omega)

/-- `circuitFn`'s outputs, evaluated at any `x`, agree with
    `runCircuitAux`'s (given matching-length `prior`, agreeing pointwise
    at `x`). -/
theorem circuitFn_agrees (x : Nat → Bool) :
    ∀ (priorFn : List ((Nat → Bool) → Bool)) (priorV : List Bool),
      priorFn.length = priorV.length →
      (∀ i, priorFn.getD i (fun _ => false) x = priorV.getD i false) →
      ∀ (c : Circuit), (circuitFn priorFn c).map (fun f => f x) = runCircuitAux x priorV c
  | priorFn, priorV, _, _, [] => by simp [circuitFn, runCircuitAux]
  | priorFn, priorV, hlen, hpre, gd :: rest => by
    simp only [circuitFn, runCircuitAux, List.map_cons]
    have hval : evalGate gd.fn (getWireFn priorFn gd.lhs x) (getWireFn priorFn gd.rhs x)
        = evalGate gd.fn (getWire x priorV gd.lhs) (getWire x priorV gd.rhs) := by
      congr 1
      · cases gd.lhs with
        | inp i => rfl
        | const b => rfl
        | gate i => simp only [getWireFn, getWire]; exact hpre i
      · cases gd.rhs with
        | inp i => rfl
        | const b => rfl
        | gate i => simp only [getWireFn, getWire]; exact hpre i
    rw [hval]
    congr 1
    apply circuitFn_agrees x (priorFn ++ [_]) (priorV ++ [_])
    · simp [hlen]
    · intro i
      rcases Nat.lt_or_ge i priorFn.length with h | h
      · rw [getDFn_append_lt priorFn _ (fun _ => false) i h, getDFn_append_lt priorV _ false i (hlen ▸ h)]
        exact hpre i
      · rcases Nat.lt_or_ge i priorFn.length.succ with h2 | h2
        · have hi : i = priorFn.length := by omega
          subst hi
          rw [getDFn_append_eq, hlen, getDFn_append_eq]
          exact hval
        · have h3 : priorV.length < i := by omega
          have h4 : priorFn.length < i := by omega
          rw [getDFn_ge (priorFn ++ [_]) i _ (by simp; omega),
              getDFn_ge (priorV ++ [_]) i _ (by simp; omega)]

theorem le_mul_two_pow (B n : Nat) : B ≤ B * 2 ^ n := by
  calc B = B * 1 := (Nat.mul_one B).symm
    _ ≤ B * 2 ^ n := Nat.mul_le_mul_left B Nat.one_le_two_pow

/-- **Degree bound for every wire computed by `circuitFn`**: if all of
    `priorFn`'s entries have degree `≤ B` (with `B ≥ 1`, covering raw
    input/const wire references too), then every wire computed while
    processing `c` has degree `≤ B * 2^(Acount c)` -- XOR-gates don't
    grow the running bound, AND-gates double it, so after `Acount c`
    AND-gates the bound is `B * 2^(Acount c)`. -/
theorem circuitFn_degLE (c : Circuit) : ∀ (priorFn : List ((Nat → Bool) → Bool)) (B : Nat),
    1 ≤ B → (∀ i, HasDegLE (priorFn.getD i (fun _ => false)) B) →
    ∀ f ∈ circuitFn priorFn c, HasDegLE f (B * 2 ^ Acount c) := by
  induction c with
  | nil => intro priorFn B hB hprior f hf; simp [circuitFn] at hf
  | cons gd rest ih =>
    intro priorFn B hB hprior f hf
    obtain ⟨fn, lhs, rhs⟩ := gd
    have hlhs : HasDegLE (getWireFn priorFn lhs) B := by
      cases lhs with
      | inp i => exact hasDegLE_mono (hasDegLE_inp i) hB
      | const b => exact hasDegLE_mono (hasDegLE_const b) (by omega)
      | gate i => simpa [getWireFn] using hprior i
    have hrhs : HasDegLE (getWireFn priorFn rhs) B := by
      cases rhs with
      | inp i => exact hasDegLE_mono (hasDegLE_inp i) hB
      | const b => exact hasDegLE_mono (hasDegLE_const b) (by omega)
      | gate i => simpa [getWireFn] using hprior i
    simp only [circuitFn, List.mem_cons] at hf
    cases fn with
    | xorLike a =>
      have hvf : HasDegLE (fun x => evalGate (GateFn.xorLike a) (getWireFn priorFn lhs x) (getWireFn priorFn rhs x)) B :=
        hasDegLE_mono (evalGate_hasDegLE_xor hlhs hrhs a) (by omega)
      have hAcount : Acount (⟨GateFn.xorLike a, lhs, rhs⟩ :: rest) = Acount rest := by
        simp [Acount]
      rw [hAcount]
      rcases hf with hf | hf
      · rw [hf]; exact hasDegLE_mono hvf (le_mul_two_pow B (Acount rest))
      · have hpriornew : ∀ i, HasDegLE ((priorFn ++ [fun x => evalGate (GateFn.xorLike a) (getWireFn priorFn lhs x) (getWireFn priorFn rhs x)]).getD i (fun _ => false)) B := by
          intro i
          rcases Nat.lt_or_ge i priorFn.length with h | h
          · rw [getDFn_append_lt priorFn _ (fun _ => false) i h]; exact hprior i
          · rcases Nat.lt_or_ge i priorFn.length.succ with h2 | h2
            · have hi : i = priorFn.length := by omega
              subst hi; rw [getDFn_append_eq]; exact hvf
            · rw [getDFn_ge (priorFn ++ [_]) i _ (by simp; omega)]
              exact hasDegLE_mono (hasDegLE_const false) (by omega)
        exact ih _ B hB hpriornew f hf
    | andLike a b c =>
      have hvf : HasDegLE (fun x => evalGate (GateFn.andLike a b c) (getWireFn priorFn lhs x) (getWireFn priorFn rhs x)) (B + B) :=
        evalGate_hasDegLE_and hlhs hrhs a b c
      have hAcount : Acount (⟨GateFn.andLike a b c, lhs, rhs⟩ :: rest) = Acount rest + 1 := by
        simp [Acount]
      have hexp : B * 2 ^ (Acount rest + 1) = (B + B) * 2 ^ Acount rest := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ Acount rest) 2, ← Nat.mul_assoc, Nat.mul_comm B 2, Nat.two_mul]
      rw [hAcount, hexp]
      rcases hf with hf | hf
      · rw [hf]; exact hasDegLE_mono hvf (le_mul_two_pow (B + B) (Acount rest))
      · have hpriornew : ∀ i, HasDegLE ((priorFn ++ [fun x => evalGate (GateFn.andLike a b c) (getWireFn priorFn lhs x) (getWireFn priorFn rhs x)]).getD i (fun _ => false)) (B + B) := by
          intro i
          rcases Nat.lt_or_ge i priorFn.length with h | h
          · rw [getDFn_append_lt priorFn _ (fun _ => false) i h]; exact hasDegLE_mono (hprior i) (by omega)
          · rcases Nat.lt_or_ge i priorFn.length.succ with h2 | h2
            · have hi : i = priorFn.length := by omega
              subst hi; rw [getDFn_append_eq]; exact hvf
            · rw [getDFn_ge (priorFn ++ [_]) i _ (by simp; omega)]
              exact hasDegLE_mono (hasDegLE_const false) (by omega)
        exact ih _ (B + B) (by omega) hpriornew f hf

/-- `getLastD` commutes with `map`, given the default value transports
    through `g`. -/
theorem getLastD_map {α β : Type} (l : List α) (g : α → β) (d : α) :
    (l.map g).getLastD (g d) = g (l.getLastD d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' => simpa using ih

/-- The last element of a nonempty list (under `getLastD`) is a member. -/
theorem getLastD_mem {α : Type} (l : List α) (d : α) (h : l ≠ []) :
    l.getLastD d ∈ l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l' =>
      have := ih (by simp)
      simp only [List.getLastD] at this ⊢
      exact List.mem_cons_of_mem a this

theorem circuitFn_length (c : Circuit) : ∀ priorFn : List ((Nat → Bool) → Bool),
    (circuitFn priorFn c).length = c.length := by
  induction c with
  | nil => intro priorFn; simp [circuitFn]
  | cons gd rest ih => intro priorFn; simp [circuitFn, ih]

/-- **Main fallback theorem** (answers "try the weak bound (log2)"):
    for ANY circuit `c` (no well-formedness hypothesis needed -- unlike
    the paper's actual item 4, this holds unconditionally), the function
    it computes has ANF degree `≤ 2 ^ (Acount c)`. Equivalently,
    `Acount c ≥ log2(deg(circuitOutput c))` -- the honest, strictly
    weaker, fully-proven fallback for item 4's `A(D) ≥ deg(f) - 1`
    (see this file's header). -/
theorem circuitOutput_hasDegLE (c : Circuit) : HasDegLE (circuitOutput c) (2 ^ Acount c) := by
  have heq : circuitOutput c = (circuitFn [] c).getLastD (fun _ => false) := by
    funext x
    show (runCircuitAux x [] c).getLastD false = (circuitFn [] c).getLastD (fun _ => false) x
    rw [← circuitFn_agrees x [] [] rfl (by intro i; simp) c,
        getLastD_map (circuitFn [] c) (fun f => f x) (fun _ => false)]
  rw [heq]
  cases c with
  | nil => simp [circuitFn]; exact hasDegLE_mono (hasDegLE_const false) (Nat.zero_le _)
  | cons gd rest =>
    have hne : circuitFn [] (gd :: rest) ≠ [] := by
      intro h
      have hlen := circuitFn_length (gd :: rest) []
      rw [h] at hlen
      simp at hlen
    have hmem := getLastD_mem (circuitFn [] (gd :: rest)) (fun _ => false) hne
    have hres := circuitFn_degLE (gd :: rest) [] 1 (Nat.le_refl 1)
      (by intro i; simp only [List.getD_nil]; exact hasDegLE_mono (hasDegLE_const false) (by omega)) _ hmem
    simpa using hres
