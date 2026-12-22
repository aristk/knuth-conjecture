import KnuthConjecture.Foundations.GateEliminationCascade
import KnuthConjecture.Foundations.GateEliminationClassify

open ValidateWeightedGENormalization (referencesInput)

/-- Weighted contribution of position `i` under assignment `x`, given a
    SIGN function (`sign i = true` ↔ $c_i=-1\equiv2\pmod3$, `false` ↔
    $c_i=1$) -- `0` if `x i` is `false`, else the coefficient's own
    residue class representative (`1` or `2`). -/
def wcontrib (sign : Nat → Bool) (i : Nat) (x : Nat → Bool) : Nat :=
  if x i then (if sign i then 2 else 1) else 0

/-- The weighted sum $\sum_{i\in S} c_i x_i$, computed directly as a sum
    of residue-class representatives (never negative) -- taking `% 3`
    at the very end (in `GMOD3`) gives the same class as the paper's
    own signed sum would, by construction. -/
def wsumOver (sign : Nat → Bool) (S : List Nat) (x : Nat → Bool) : Nat :=
  (S.map (fun i => wcontrib sign i x)).sum

def GMOD3 (sign : Nat → Bool) (r : Nat) (S : List Nat) (x : Nat → Bool) : Bool :=
  decide (wsumOver sign S x % 3 = r % 3)

/-- **Sanity check that `GMOD3` really generalizes `MODOver`**, not
    just resembles it: with every coefficient `+1` (`sign ≡ false` on
    `S`), `GMOD3` computes EXACTLY `MODOver 3 r S`. -/
theorem GMOD3_eq_MODOver_of_sign_false (sign : Nat → Bool) (r : Nat) (S : List Nat) (x : Nat → Bool)
    (hsign : ∀ i ∈ S, sign i = false) :
    GMOD3 sign r S x = MODOver 3 r S x := by
  unfold GMOD3 MODOver wsumOver popcountOver
  have hsum : (S.map (fun i => wcontrib sign i x)).sum = S.countP x := by
    induction S with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.countP_cons]
      have hsign' : ∀ i ∈ rest, sign i = false := fun i hi => hsign i (List.mem_cons_of_mem a hi)
      rw [ih hsign']
      have ha : sign a = false := hsign a (by simp)
      unfold wcontrib
      rw [ha]
      by_cases h : x a <;> simp [h] <;> omega
  rw [hsum]

/-- `wsumOver` splits off position `i`'s own contribution -- the
    `wsumOver` analogue of `popcountOver_erase_eq`. -/
theorem wsumOver_erase_eq (sign : Nat → Bool) (S : List Nat) (i : Nat) (hi : i ∈ S) (x : Nat → Bool) :
    wsumOver sign S x = wsumOver sign (S.erase i) x + wcontrib sign i x := by
  unfold wsumOver
  induction S with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.mem_cons] at hi
    rcases hi with heq | hmem
    · subst heq
      simp [List.erase_cons_head]
      omega
    · by_cases hai : a = i
      · subst hai
        simp [List.erase_cons_head]
        omega
      · rw [List.erase_cons_tail (by simpa using hai)]
        simp only [List.map_cons, List.sum_cons]
        rw [ih hmem]
        omega

/-- Updating a position OUTSIDE `S` never changes `wsumOver S` -- the
    `wsumOver` analogue of `popcountOver_upd_notMem`. -/
theorem wsumOver_upd_notMem (sign : Nat → Bool) (S : List Nat) (i : Nat) (hi : i ∉ S) (v : Bool)
    (x : Nat → Bool) :
    wsumOver sign S (upd x i v) = wsumOver sign S x := by
  unfold wsumOver
  congr 1
  apply List.map_congr_left
  intro k hk
  have hxk : (upd x i v) k = x k := by
    unfold upd
    rw [ite_eq_right]
    rintro rfl
    exact hi hk
  unfold wcontrib
  rw [hxk]

/-- The contribution a FIXED position `i` (set to constant `c`) makes
    to `wsumOver`, independent of any other input's value. -/
def fixedContrib (sign : Nat → Bool) (i : Nat) (c : Bool) : Nat :=
  if c then (if sign i then 2 else 1) else 0

/-- **The correctness-on-`S` notion** this whole file's header has been
    flagging as unbuilt: a circuit `c` correctly computes `GMOD3 sign r
    S` on every input -- the direct analogue of
    `GateEliminationMOD3Bound.lean`'s own `hcomputes : ∀ x, circuitOutput
    c x = MOD 3 r n x` (the shape a real end-to-end $2.7n$ theorem for
    THIS function would need), generalized from `MOD` to `GMOD3`. -/
def CorrectOn (sign : Nat → Bool) (r : Nat) (S : List Nat) (c : Circuit) : Prop :=
  ∀ x, circuitOutput c x = GMOD3 sign r S x

def CorrectOnCoset (sign : Nat → Bool) (r : Nat) (S : List Nat) (c : Circuit) (x0 : Nat → Bool)
    (D : List (Nat → Bool)) : Prop :=
  ∀ mask : List Bool, circuitOutput c (fun i => xor (x0 i) (spanShift D mask i)) = GMOD3 sign r S (fun i => xor (x0 i) (spanShift D mask i))

/-- **The general bridge this file's own docstring above flags as
    missing, ONE direction of it.** `CorrectOn` (correct EVERYWHERE)
    trivially specializes to `CorrectOnCoset` (correct on one affine
    coset) for ANY `x0`, ANY `D` -- not just the `D = []` case the
    docstring above names. This is the CHEAP direction: it lets a
    `CorrectOn`-preserving reduction (`CorrectOn_redirect_good_gen` and
    everything built on it, `ValidateCase4cdCorrectOnInfra.lean`) satisfy
    a `CorrectOnCoset` PROOF OBLIGATION for free, e.g. `Case4Credit`'s own
    conclusion (`ValidateCase4Discharge.lean`). It does NOT help with a
    `CorrectOnCoset` HYPOTHESIS (`Case4Credit`'s own INPUT side, on the
    circuit BEFORE reduction) -- that direction is genuinely false in
    general (a coset-only fact says nothing about points outside it), and
    turning `case4cd_m5_full_general_correctOn`-style transport into a
    `CorrectOnCoset`-hypothesis-compatible version remains real,
    unstarted work (coset-compatibility of each `projectCircuit`/
    `substCircuit`-based input-transform is not automatic -- `main.tex`'s
    own "movable inside `S` independently of the rest" caveat, lines
    ~1063-1073, is exactly this same kind of subtlety elsewhere in this
    project). -/
theorem CorrectOnCoset_of_CorrectOn (sign : Nat → Bool) (r : Nat) (S : List Nat) (c : Circuit)
    (x0 : Nat → Bool) (D : List (Nat → Bool)) (hcorrect : CorrectOn sign r S c) :
    CorrectOnCoset sign r S c x0 D :=
  fun mask => hcorrect (fun i => xor (x0 i) (spanShift D mask i))

/-- `wsumOver`'s own two-arbitrary-position split -- the direct analogue
    of `ModInSkn.lean`'s `popcountOver_two_arbitrary`, same proof shape
    (`wsumOver_erase_eq` twice + `wsumOver_upd_notMem` once), generalized
    from `+1` contributions to `fixedContrib`. -/
theorem wsumOver_two_arbitrary (sign : Nat → Bool) (S : List Nat) (hS : S.Nodup) (i j : Nat)
    (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) (vi vj : Bool) (x : Nat → Bool) :
    wsumOver sign S (upd (upd x i vi) j vj) =
      wsumOver sign ((S.erase i).erase j) x + fixedContrib sign i vi + fixedContrib sign j vj := by
  have step1 := wsumOver_erase_eq sign S i hi (upd (upd x i vi) j vj)
  have hyi : (upd (upd x i vi) j vj) i = vi := by simp [upd, hij]
  have hcontrib_i : wcontrib sign i (upd (upd x i vi) j vj) = fixedContrib sign i vi := by
    unfold wcontrib fixedContrib; rw [hyi]
  rw [hcontrib_i] at step1
  have hinotmem : i ∉ S.erase i := not_mem_erase_self_of_nodup S hS i hi
  have step2 : wsumOver sign (S.erase i) (upd (upd x i vi) j vj)
      = wsumOver sign (S.erase i) (upd x j vj) := by
    have hthis := wsumOver_upd_notMem sign (S.erase i) i hinotmem vi (upd x j vj)
    have hcomm : upd (upd x j vj) i vi = upd (upd x i vi) j vj := by
      funext k
      simp only [upd]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
    rw [hcomm] at hthis
    exact hthis
  rw [step2] at step1
  have hjmem : j ∈ S.erase i := (List.mem_erase_of_ne (Ne.symm hij)).mpr hj
  have step3 := wsumOver_erase_eq sign (S.erase i) j hjmem (upd x j vj)
  have hyj : (upd x j vj) j = vj := by simp [upd]
  have hcontrib_j : wcontrib sign j (upd x j vj) = fixedContrib sign j vj := by
    unfold wcontrib fixedContrib; rw [hyj]
  rw [hcontrib_j] at step3
  have step4 : wsumOver sign ((S.erase i).erase j) (upd x j vj)
      = wsumOver sign ((S.erase i).erase j) x := by
    have hjnotmem : j ∉ (S.erase i).erase j :=
      not_mem_erase_self_of_nodup (S.erase i) (List.Nodup.erase i hS) j hjmem
    exact wsumOver_upd_notMem sign ((S.erase i).erase j) j hjnotmem vj x
  rw [step4] at step3
  omega

/-- **Any residue mod 3 is reachable** using just TWO positions of a
    `Nodup` list `T` with `T.length ≥ 2` -- the constructive witness
    `GMOD3_restrict_pairwise_distinct` needs, generalizing `ModInSkn
    .lean`'s own `popcountOver_mkInputList` (which reaches any COUNT
    `0..T.length` via a whole prefix) to the weighted setting, where
    reaching an exact count is not the goal -- reaching a RESIDUE mod 3
    is, and two positions with `±1`-class contributions always suffice
    (`{0,c_a,c_b,c_a+c_b} mod 3` covers `{0,1,2}` for ANY `c_a,c_b ∈
    {1,2}`, checked by `omega` after the 4-way case split below). -/
theorem wsumOver_zero (sign : Nat → Bool) (S : List Nat) : wsumOver sign S (fun _ => false) = 0 := by
  unfold wsumOver wcontrib
  induction S with
  | nil => rfl
  | cons a rest ih => simpa using ih

theorem wsumOver_hit_residue (sign : Nat → Bool) (T : List Nat) (hT : T.Nodup) (hT2 : 2 ≤ T.length)
    (target : Nat) : ∃ y : Nat → Bool, wsumOver sign T y % 3 = target % 3 := by
  obtain ⟨a, b, rest, hTeq⟩ : ∃ a b rest, T = a :: b :: rest := by
    match T, hT2 with
    | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
  subst hTeq
  obtain ⟨haBrest, hRestNodup⟩ := List.nodup_cons.mp hT
  have hab : a ≠ b := fun h => haBrest (h ▸ List.mem_cons_self)
  have ha : a ∈ a :: b :: rest := List.mem_cons_self
  have hb : b ∈ a :: b :: rest := List.mem_cons_of_mem a List.mem_cons_self
  have hca : fixedContrib sign a true = 1 ∨ fixedContrib sign a true = 2 := by
    unfold fixedContrib; cases sign a <;> simp
  have hcb : fixedContrib sign b true = 1 ∨ fixedContrib sign b true = 2 := by
    unfold fixedContrib; cases sign b <;> simp
  have hca0 : fixedContrib sign a false = 0 := rfl
  have hcb0 : fixedContrib sign b false = 0 := rfl
  have hbase : wsumOver sign rest (fun _ => false) = 0 := wsumOver_zero sign rest
  have herase : ((a :: b :: rest).erase a).erase b = rest := by simp [List.erase_cons_head]
  have hkey : ∀ p q : Bool, wsumOver sign (a :: b :: rest) (upd (upd (fun _ => false) a p) b q)
      = fixedContrib sign a p + fixedContrib sign b q := by
    intro p q
    rw [wsumOver_two_arbitrary sign (a :: b :: rest) hT a b hab ha hb p q (fun _ => false),
      herase, hbase]
    omega
  have hcover : (target % 3 = 0 % 3) ∨ (target % 3 = fixedContrib sign a true % 3) ∨
      (target % 3 = fixedContrib sign b true % 3) ∨
      (target % 3 = (fixedContrib sign a true + fixedContrib sign b true) % 3) := by
    have ht3 : target % 3 < 3 := Nat.mod_lt _ (by omega)
    rcases hca with hca | hca <;> rcases hcb with hcb | hcb <;> omega
  rcases hcover with h | h | h | h
  · exact ⟨upd (upd (fun _ => false) a false) b false, by rw [hkey false false]; omega⟩
  · exact ⟨upd (upd (fun _ => false) a true) b false, by rw [hkey true false]; omega⟩
  · exact ⟨upd (upd (fun _ => false) a false) b true, by rw [hkey false true]; omega⟩
  · exact ⟨upd (upd (fun _ => false) a true) b true, by rw [hkey true true]; omega⟩
