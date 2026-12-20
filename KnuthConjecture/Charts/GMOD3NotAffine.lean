import KnuthConjecture.Foundations.GMOD3

/-- A single ANF term of length `≤ 1` cancels across an `(i,j)`
    rectangle: it is either the constant `1`, or a literal, and a literal
    either ignores both coordinates or flips with exactly one of them. -/
theorem term_rect_cancel (t : List Nat) (ht : t.length ≤ 1) (i j : Nat) (hij : i ≠ j)
    (x : Nat → Bool) :
    xor (xor (t.all (fun m => (upd (upd x i false) j false) m))
             (t.all (fun m => (upd (upd x i true) j false) m)))
        (xor (t.all (fun m => (upd (upd x i false) j true) m))
             (t.all (fun m => (upd (upd x i true) j true) m))) = false := by
  match t, ht with
  | [], _ => rfl
  | [m], _ =>
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    by_cases hmi : m = i
    · subst hmi
      simp [upd]
    · by_cases hmj : m = j
      · subst hmj
        simp [upd]
      · simp [upd, hmi, hmj]

/-- Bool bookkeeping: if the head values cancel across the rectangle
    and the tail values do too, so do the `xor`-combined ones. -/
theorem xor4_split (A1 A2 A3 A4 B1 B2 B3 B4 : Bool)
    (hA : xor (xor A1 A2) (xor A3 A4) = false)
    (hB : xor (xor B1 B2) (xor B3 B4) = false) :
    xor (xor (xor A1 B1) (xor A2 B2)) (xor (xor A3 B3) (xor A4 B4)) = false := by
  revert hA hB
  cases A1 <;> cases A2 <;> cases A3 <;> cases A4 <;>
    cases B1 <;> cases B2 <;> cases B3 <;> cases B4 <;> decide

/-- The whole ANF sum cancels across the rectangle: induction on the
    term list, `term_rect_cancel` at the head, `xor4_split` to combine. -/
theorem foldr_rect_cancel (terms : List (List Nat)) (hlen : ∀ t ∈ terms, t.length ≤ 1)
    (i j : Nat) (hij : i ≠ j) (x : Nat → Bool) :
    xor (xor (terms.foldr
                (fun t acc => xor (t.all fun m => (upd (upd x i false) j false) m) acc) false)
             (terms.foldr
                (fun t acc => xor (t.all fun m => (upd (upd x i true) j false) m) acc) false))
        (xor (terms.foldr
                (fun t acc => xor (t.all fun m => (upd (upd x i false) j true) m) acc) false)
             (terms.foldr
                (fun t acc => xor (t.all fun m => (upd (upd x i true) j true) m) acc) false))
      = false := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    have hcancel := term_rect_cancel t (hlen t List.mem_cons_self) i j hij x
    have hrest := ih (fun s hs => hlen s (List.mem_cons_of_mem t hs))
    simp only [List.foldr_cons]
    exact xor4_split _ _ _ _ _ _ _ _ hcancel hrest

/-- **The four-point test.** An affine function's values at the corners
    of any `(i,j)` rectangle XOR to `0`. -/
theorem hasDegLE_one_rect (f : (Nat → Bool) → Bool) (h : HasDegLE f 1)
    (i j : Nat) (hij : i ≠ j) (x : Nat → Bool) :
    xor (xor (f (upd (upd x i false) j false)) (f (upd (upd x i true) j false)))
        (xor (f (upd (upd x i false) j true)) (f (upd (upd x i true) j true))) = false := by
  obtain ⟨terms, hlen, heval⟩ := h
  rw [heval, heval, heval, heval]
  exact foldr_rect_cancel terms hlen i j hij x

/-- The four-point test at a base weighted sum `B`, with the two
    coefficients `a, b`, against residue `r`. -/
def rectXor (B a b r : Nat) : Bool :=
  xor (xor (decide (B % 3 = r % 3)) (decide ((B + a) % 3 = r % 3)))
      (xor (decide ((B + b) % 3 = r % 3)) (decide ((B + a + b) % 3 = r % 3)))

/-- **Exactly one residue class of `r` survives the test at a given
    base, and shifting the base by any `c_k ∈ {1,2}` moves it.** So one
    of the two base points always exposes the violation. Finite check
    over `a, b, c_k ∈ {1,2}` and `r % 3 ∈ {0,1,2}`. -/
theorem rect_violation_exists (a b ck r : Nat)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hck : ck = 1 ∨ ck = 2) :
    rectXor 0 a b r = true ∨ rectXor ck a b r = true := by
  have hr : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  unfold rectXor
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hck with rfl | rfl <;>
    rcases hr with hr | hr | hr <;> rw [hr] <;> decide

/-- The four corner values of `GMOD3` over an `(i,j)` rectangle, as
    `rectXor` of the base sum and the two coefficients. -/
theorem GMOD3_rect_eq (sign : Nat → Bool) (r : Nat) (S : List Nat) (hS : S.Nodup)
    (i j : Nat) (hij : i ≠ j) (hi : i ∈ S) (hj : j ∈ S) (x : Nat → Bool) :
    xor (xor (GMOD3 sign r S (upd (upd x i false) j false))
             (GMOD3 sign r S (upd (upd x i true) j false)))
        (xor (GMOD3 sign r S (upd (upd x i false) j true))
             (GMOD3 sign r S (upd (upd x i true) j true)))
      = rectXor (wsumOver sign ((S.erase i).erase j) x)
          (fixedContrib sign i true) (fixedContrib sign j true) r := by
  unfold GMOD3 rectXor
  rw [wsumOver_two_arbitrary sign S hS i j hij hi hj false false x,
      wsumOver_two_arbitrary sign S hS i j hij hi hj true false x,
      wsumOver_two_arbitrary sign S hS i j hij hi hj false true x,
      wsumOver_two_arbitrary sign S hS i j hij hi hj true true x]
  have h0i : fixedContrib sign i false = 0 := rfl
  have h0j : fixedContrib sign j false = 0 := rfl
  simp only [h0i, h0j, Nat.add_zero]

/-- The base sum over `S \ {i,j}` at the all-false point is `0`, and at
    the indicator of a third position `k` it is `c_k`. -/
theorem base_sums (sign : Nat → Bool) (S : List Nat) (hS : S.Nodup) (i j k : Nat)
    (hki : k ≠ i) (hkj : k ≠ j) (hk : k ∈ S) :
    wsumOver sign ((S.erase i).erase j) (fun _ => false) = 0 ∧
    wsumOver sign ((S.erase i).erase j) (upd (fun _ => false) k true)
      = fixedContrib sign k true := by
  refine ⟨wsumOver_zero sign _, ?_⟩
  have hkS : k ∈ (S.erase i).erase j :=
    (List.mem_erase_of_ne hkj).mpr ((List.mem_erase_of_ne hki).mpr hk)
  have hnd : ((S.erase i).erase j).Nodup := List.Nodup.erase j (List.Nodup.erase i hS)
  have hstep := wsumOver_erase_eq sign ((S.erase i).erase j) k hkS (upd (fun _ => false) k true)
  have hc : wcontrib sign k (upd (fun _ => false) k true) = fixedContrib sign k true := by
    unfold wcontrib fixedContrib; simp [upd]
  rw [hc] at hstep
  have hknot : k ∉ ((S.erase i).erase j).erase k :=
    not_mem_erase_self_of_nodup _ hnd k hkS
  have hrest := wsumOver_upd_notMem sign (((S.erase i).erase j).erase k) k hknot true
    (fun _ => false)
  rw [hrest, wsumOver_zero] at hstep
  omega

/-- **`GMOD3` is not affine**, for ANY coefficient vector `sign` and ANY
    residue `r`, as soon as `S` has three distinct positions. -/
theorem not_hasDegLE_one_GMOD3 (sign : Nat → Bool) (r : Nat) (S : List Nat) (hS : S.Nodup)
    (i j k : Nat) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    ¬ HasDegLE (GMOD3 sign r S) 1 := by
  intro hdeg
  obtain ⟨hB0, hBk⟩ := base_sums sign S hS i j k hki hkj hk
  have hzero := hasDegLE_one_rect (GMOD3 sign r S) hdeg i j hij (fun _ => false)
  have hone := hasDegLE_one_rect (GMOD3 sign r S) hdeg i j hij (upd (fun _ => false) k true)
  rw [GMOD3_rect_eq sign r S hS i j hij hi hj, hB0] at hzero
  rw [GMOD3_rect_eq sign r S hS i j hij hi hj, hBk] at hone
  have ha : fixedContrib sign i true = 1 ∨ fixedContrib sign i true = 2 := by
    unfold fixedContrib; cases sign i <;> simp
  have hb : fixedContrib sign j true = 1 ∨ fixedContrib sign j true = 2 := by
    unfold fixedContrib; cases sign j <;> simp
  have hc : fixedContrib sign k true = 1 ∨ fixedContrib sign k true = 2 := by
    unfold fixedContrib; cases sign k <;> simp
  rcases rect_violation_exists _ _ _ r ha hb hc with h | h
  · rw [hzero] at h; cases h
  · rw [hone] at h; cases h
