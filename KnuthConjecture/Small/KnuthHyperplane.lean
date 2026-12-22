import KnuthConjecture.Small.KnuthShift

set_option autoImplicit false
namespace KnuthHyperplane
open KnuthMenu KnuthShift KnuthCofactorParity

theorem pc_succ (n : Nat) (y : Nat → Bool) :
    popcountBelow (n + 1) y = popcountBelow n y + bn (y n) :=
  popcountBelow_succ_bn n y

theorem pc_true (n : Nat) : popcountBelow n (fun _ => true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pc_succ, ih]; rfl

/-- **Four regions.** The popcount splits over the regions of two masks. -/
theorem pc_four (n : Nat) (L v y : Nat → Bool) :
    popcountBelow n y = popcountBelow n (fun i => L i && v i && y i) +
      popcountBelow n (fun i => L i && !v i && y i) +
      popcountBelow n (fun i => !L i && v i && y i) +
      popcountBelow n (fun i => !L i && !v i && y i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [pc_succ]
      rw [ih]
      cases L n <;> cases v n <;> cases y n <;> simp [bn] <;> omega

/-- Complementing inside a region. -/
theorem pc_compl (n : Nat) (R y : Nat → Bool) :
    popcountBelow n (fun i => R i && !y i) + popcountBelow n (fun i => R i && y i) =
      popcountBelow n R := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [pc_succ]
      rw [← ih]
      cases R n <;> cases y n <;> simp [bn] <;> omega

theorem parity_succ (P : Nat) (b : Bool) :
    decide ((P + bn b) % 2 = 1) = xor (decide (P % 2 = 1)) b := by
  cases b
  · simp [bn]
  · by_cases h : P % 2 = 1
    · have h' : ¬ (P + bn true) % 2 = 1 := by simp [bn]; omega
      rw [decide_eq_false h', decide_eq_true h]
      rfl
    · have h' : (P + bn true) % 2 = 1 := by simp [bn]; omega
      rw [decide_eq_true h', decide_eq_false h]
      rfl

/-- The dot product is the parity of the common popcount. -/
theorem dot_parity (n : Nat) (L x : Nat → Bool) :
    dot n L x = decide (popcountBelow n (fun i => L i && x i) % 2 = 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show xor (dot n L x) (L n && x n) = _
      rw [ih, pc_succ, parity_succ]

/-- Up to `k` indices below `n` in the region `R`, taken from the top. -/
def pick (R : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _ => fun _ => false
  | n + 1, k => if (R n && decide (0 < k)) = true then upd (pick R n (k - 1)) n true else pick R n k

theorem pick_sub (R : Nat → Bool) : ∀ n k i, pick R n k i = true → R i = true ∧ i < n
  | 0, _, _, h => by simp [pick] at h
  | n + 1, k, i, h => by
      simp only [pick] at h
      split at h
      · rename_i hc
        simp only [upd] at h
        split at h
        · rename_i hi
          subst hi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ⟨hc.1, by omega⟩
        · have := pick_sub R n (k - 1) i h
          exact ⟨this.1, by omega⟩
      · have := pick_sub R n k i h
        exact ⟨this.1, by omega⟩

theorem pick_false {R : Nat → Bool} {n k i : Nat} (h : R i = false) : pick R n k i = false := by
  cases hp : pick R n k i
  · rfl
  · rw [(pick_sub R n k i hp).1] at h
    cases h

theorem pick_top (R : Nat → Bool) (n k : Nat) : pick R n k n = false := by
  cases hp : pick R n k n
  · rfl
  · exact absurd (pick_sub R n k n hp).2 (Nat.lt_irrefl n)

theorem pick_count (R : Nat → Bool) : ∀ n k, k ≤ popcountBelow n R →
    popcountBelow n (pick R n k) = k
  | 0, k, h => by
      simp only [popcountBelow, List.range_zero, List.countP_nil] at h ⊢
      omega
  | n + 1, k, h => by
      rw [pc_succ] at h
      simp only [pick]
      by_cases hc : (R n && decide (0 < k)) = true
      · rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [pc_succ, popcountBelow_upd_ge n n (Nat.le_refl n),
          pick_count R n (k - 1) (by rw [hc.1] at h; simp [bn] at h; omega)]
        simp [upd, bn]
        omega
      · rw [ite_eq_right hc]
        rw [pc_succ, pick_top, pick_count R n k ?_]
        · rfl
        · by_cases hR : R n = true
          · have hk : k = 0 := by
              simp only [hR, Bool.true_and, decide_eq_true_eq] at hc
              omega
            omega
          · simp only [Bool.not_eq_true] at hR
            rw [hR] at h
            simpa [bn] using h

/-- A point with `p, q, s, t` ones in the four regions of `L` and `v`. -/
def mk (n : Nat) (L v : Nat → Bool) (p q s t : Nat) : Nat → Bool := fun i =>
  pick (fun j => L j && v j) n p i || pick (fun j => L j && !v j) n q i ||
    pick (fun j => !L j && v j) n s i || pick (fun j => !L j && !v j) n t i

theorem mk_regions (n : Nat) (L v : Nat → Bool) (p q s t i : Nat) :
    (L i && v i && mk n L v p q s t i) = pick (fun j => L j && v j) n p i ∧
    (L i && !v i && mk n L v p q s t i) = pick (fun j => L j && !v j) n q i ∧
    (!L i && v i && mk n L v p q s t i) = pick (fun j => !L j && v j) n s i ∧
    (!L i && !v i && mk n L v p q s t i) = pick (fun j => !L j && !v j) n t i := by
  unfold mk
  cases hL : L i <;> cases hv : v i
  · have e1 : pick (fun j => L j && v j) n p i = false := pick_false (by simp [hL])
    have e2 : pick (fun j => L j && !v j) n q i = false := pick_false (by simp [hL])
    have e3 : pick (fun j => !L j && v j) n s i = false := pick_false (by simp [hL, hv])
    simp [e1, e2, e3]
  · have e1 : pick (fun j => L j && v j) n p i = false := pick_false (by simp [hL])
    have e2 : pick (fun j => L j && !v j) n q i = false := pick_false (by simp [hL])
    have e4 : pick (fun j => !L j && !v j) n t i = false := pick_false (by simp [hL, hv])
    simp [e1, e2, e4]
  · have e1 : pick (fun j => L j && v j) n p i = false := pick_false (by simp [hv])
    have e3 : pick (fun j => !L j && v j) n s i = false := pick_false (by simp [hL])
    have e4 : pick (fun j => !L j && !v j) n t i = false := pick_false (by simp [hL])
    simp [e1, e3, e4]
  · have e2 : pick (fun j => L j && !v j) n q i = false := pick_false (by simp [hv])
    have e3 : pick (fun j => !L j && v j) n s i = false := pick_false (by simp [hL])
    have e4 : pick (fun j => !L j && !v j) n t i = false := pick_false (by simp [hL])
    simp [e2, e3, e4]

/-- **Realization.** The point `mk` has the prescribed counts, weight, shifted weight, and
position with respect to `H`. -/
theorem realize (n : Nat) (L v : Nat → Bool) {p q s t : Nat}
    (hp : p ≤ popcountBelow n (fun i => L i && v i))
    (hq : q ≤ popcountBelow n (fun i => L i && !v i))
    (hs : s ≤ popcountBelow n (fun i => !L i && v i))
    (ht : t ≤ popcountBelow n (fun i => !L i && !v i)) :
    dot n L (mk n L v p q s t) = decide ((p + q) % 2 = 1) ∧
      popcountBelow n (mk n L v p q s t) = p + q + s + t ∧
      popcountBelow n (flipBelow n v (mk n L v p q s t)) =
        popcountBelow n (fun i => L i && v i) - p + q +
          (popcountBelow n (fun i => !L i && v i) - s) + t := by
  have c1 : popcountBelow n (fun i => L i && v i && mk n L v p q s t i) = p := by
    rw [popcountBelow_congr n _ _ (fun i _ => (mk_regions n L v p q s t i).1)]
    exact pick_count _ n p hp
  have c2 : popcountBelow n (fun i => L i && !v i && mk n L v p q s t i) = q := by
    rw [popcountBelow_congr n _ _ (fun i _ => (mk_regions n L v p q s t i).2.1)]
    exact pick_count _ n q hq
  have c3 : popcountBelow n (fun i => !L i && v i && mk n L v p q s t i) = s := by
    rw [popcountBelow_congr n _ _ (fun i _ => (mk_regions n L v p q s t i).2.2.1)]
    exact pick_count _ n s hs
  have c4 : popcountBelow n (fun i => !L i && !v i && mk n L v p q s t i) = t := by
    rw [popcountBelow_congr n _ _ (fun i _ => (mk_regions n L v p q s t i).2.2.2)]
    exact pick_count _ n t ht
  refine ⟨?_, ?_, ?_⟩
  · rw [dot_parity, pc_four n (fun _ => true) v]
    have z3 : popcountBelow n (fun i => !(fun _ => true) i && v i &&
        (L i && mk n L v p q s t i)) = 0 := by
      rw [popcountBelow_congr n _ (fun _ => false) (fun i _ => by simp)]
      simp [popcountBelow]
    have z4 : popcountBelow n (fun i => !(fun _ => true) i && !v i &&
        (L i && mk n L v p q s t i)) = 0 := by
      rw [popcountBelow_congr n _ (fun _ => false) (fun i _ => by simp)]
      simp [popcountBelow]
    have y1 : popcountBelow n (fun i => (fun _ => true) i && v i &&
        (L i && mk n L v p q s t i)) = p := by
      rw [popcountBelow_congr n _ (fun i => L i && v i && mk n L v p q s t i)
        (fun i _ => by cases L i <;> cases v i <;> rfl)]
      exact c1
    have y2 : popcountBelow n (fun i => (fun _ => true) i && !v i &&
        (L i && mk n L v p q s t i)) = q := by
      rw [popcountBelow_congr n _ (fun i => L i && !v i && mk n L v p q s t i)
        (fun i _ => by cases L i <;> cases v i <;> rfl)]
      exact c2
    simp only [y1, y2, z3, z4, Nat.add_zero]
  · rw [pc_four n L v, c1, c2, c3, c4]
  · rw [pc_four n L v]
    have f1 : popcountBelow n (fun i => L i && v i && flipBelow n v (mk n L v p q s t) i) =
        popcountBelow n (fun i => L i && v i) - p := by
      have h := pc_compl n (fun i => L i && v i) (mk n L v p q s t)
      rw [c1] at h
      rw [popcountBelow_congr n _ (fun i => L i && v i && !mk n L v p q s t i) (fun i hi => by
        simp only [flipBelow, ite_eq_left hi]
        cases L i <;> cases v i <;> simp)]
      omega
    have f2 : popcountBelow n (fun i => L i && !v i && flipBelow n v (mk n L v p q s t) i) = q := by
      rw [popcountBelow_congr n _ (fun i => L i && !v i && mk n L v p q s t i) (fun i hi => by
        simp only [flipBelow, ite_eq_left hi]
        cases L i <;> cases v i <;> simp)]
      exact c2
    have f3 : popcountBelow n (fun i => !L i && v i && flipBelow n v (mk n L v p q s t) i) =
        popcountBelow n (fun i => !L i && v i) - s := by
      have h := pc_compl n (fun i => !L i && v i) (mk n L v p q s t)
      rw [c3] at h
      rw [popcountBelow_congr n _ (fun i => !L i && v i && !mk n L v p q s t i) (fun i hi => by
        simp only [flipBelow, ite_eq_left hi]
        cases L i <;> cases v i <;> simp)]
      omega
    have f4 : popcountBelow n (fun i => !L i && !v i && flipBelow n v (mk n L v p q s t) i) = t := by
      rw [popcountBelow_congr n _ (fun i => !L i && !v i && mk n L v p q s t i) (fun i hi => by
        simp only [flipBelow, ite_eq_left hi]
        cases L i <;> cases v i <;> simp)]
      exact c4
    rw [f1, f2, f3, f4]

theorem mod3_cases (X : Nat) : X % 3 = 0 ∨ X % 3 = 1 ∨ X % 3 = 2 := by omega

/-- A period condition at one point: equal residues, or the two weights and `r` are the three
residues. -/
theorem per_key {A B r : Nat} (h : (A % 3 = r % 3 ↔ B % 3 = r % 3)) :
    A % 3 = B % 3 ∨ (A + B + r) % 3 = 0 := by
  rcases mod3_cases A with ha | ha | ha <;> rcases mod3_cases B with hb | hb | hb <;>
    rcases mod3_cases r with hr | hr | hr <;> omega

/-- An antiperiod condition at one point: different residues, one of them `r`. -/
theorem anti_key {A B r : Nat} (h : (A % 3 = r % 3 ↔ ¬ B % 3 = r % 3)) :
    A % 3 ≠ B % 3 ∧ (A % 3 = r % 3 ∨ B % 3 = r % 3) := by
  rcases mod3_cases A with ha | ha | ha <;> rcases mod3_cases B with hb | hb | hb <;>
    rcases mod3_cases r with hr | hr | hr <;> omega

/-- A point with `p ≤ 1`, `q ≤ 1` on the hyperplane. -/
theorem base_point {a1 a2 c : Nat} (hu : 1 ≤ a1 + a2) (hc : c ≤ 1) :
    ∃ p0 q0, p0 ≤ a1 ∧ q0 ≤ a2 ∧ p0 ≤ 1 ∧ q0 ≤ 1 ∧ (p0 + q0) % 2 = c := by
  by_cases hc0 : c = 0
  · exact ⟨0, 0, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases ha1 : 1 ≤ a1
    · exact ⟨1, 0, ha1, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩

/-- **Periods, arithmetically.** -/
theorem period_arith {a1 a2 a3 a4 r c : Nat} (hn : 6 ≤ a1 + a2 + a3 + a4)
    (hσ : (a1 + a2 + a3 + a4 + r) % 3 ≠ 0) (heven : a1 % 2 = 0) (hw : 1 ≤ a1 + a3)
    (hu : 1 ≤ a1 + a2) (hc : c ≤ 1)
    (H0 : ∀ p q s t, p ≤ a1 → q ≤ a2 → s ≤ a3 → t ≤ a4 → (p + q) % 2 = c →
      ((a1 - p + q + (a3 - s) + t) % 3 = r % 3 ↔ (p + q + s + t) % 3 = r % 3)) :
    (a1 = 2 ∧ a2 = 0 ∧ a3 = 0 ∧ c = 1) ∨
      (a1 = 0 ∧ a2 = 1 ∧ a4 = 0 ∧ (c + 1) % 3 = (a1 + a2 + a3 + a4 + r) % 3) := by
  have H : ∀ p q s t, p ≤ a1 → q ≤ a2 → s ≤ a3 → t ≤ a4 → (p + q) % 2 = c →
      (a1 - p + q + (a3 - s) + t) % 3 = (p + q + s + t) % 3 ∨
        (a1 - p + q + (a3 - s) + t + (p + q + s + t) + r) % 3 = 0 :=
    fun p q s t hp hq hs ht hpq => per_key (H0 p q s t hp hq hs ht hpq)
  obtain ⟨p0, q0, hp0, hq0, hp01, hq01, hpq0⟩ := base_point hu hc
  by_cases h4 : 1 ≤ a4
  · -- a point outside both masks: the shift keeps every weight residue
    have hD : ∀ p q s, p ≤ a1 → q ≤ a2 → s ≤ a3 → (p + q) % 2 = c →
        (a1 - p + (a3 - s)) % 3 = (p + s) % 3 := by
      intro p q s hp hq hs hpq
      have e0 := H p q s 0 hp hq hs (by omega) hpq
      have e1 := H p q s 1 hp hq hs h4 hpq
      omega
    left
    by_cases h3 : 1 ≤ a3
    · exfalso
      have := hD p0 q0 0 hp0 hq0 (by omega) hpq0
      have := hD p0 q0 1 hp0 hq0 h3 hpq0
      omega
    · by_cases h2 : 1 ≤ a2
      · exfalso
        have := hD 0 c 0 (by omega) (by omega) (by omega) (by omega)
        have := hD 1 (1 - c) 0 (by omega) (by omega) (by omega) (by omega)
        omega
      · by_cases h1 : 3 ≤ a1
        · exfalso
          have := hD c 0 0 (by omega) (by omega) (by omega) (by omega)
          have := hD (c + 2) 0 0 (by omega) (by omega) (by omega) (by omega)
          omega
        · have := hD c 0 0 (by omega) (by omega) (by omega) (by omega)
          omega
  · by_cases h3 : 1 ≤ a3
    · -- a point of `v` outside `L`: the residue of `q` is forced
      have hQ : ∀ p q, p ≤ a1 → q ≤ a2 → (p + q) % 2 = c → q % 3 = (r + a1 + a3) % 3 := by
        intro p q hp hq hpq
        have e0 := H p q 0 0 hp hq (by omega) (by omega) hpq
        have e1 := H p q 1 0 hp hq h3 (by omega) hpq
        omega
      by_cases h2 : a2 = 0
      · exfalso
        have := hQ p0 q0 hp0 hq0 hpq0
        omega
      · by_cases h1 : 1 ≤ a1
        · exfalso
          have := hQ 0 c (by omega) (by omega) (by omega)
          have := hQ 1 (1 - c) (by omega) (by omega) (by omega)
          omega
        · by_cases h2' : a2 = 1
          · right
            have := hQ 0 c (by omega) (by omega) (by omega)
            omega
          · exfalso
            by_cases hc0 : c = 0
            · have := hQ 0 0 (by omega) (by omega) (by omega)
              have := hQ 0 2 (by omega) (by omega) (by omega)
              omega
            · by_cases h2'' : 3 ≤ a2
              · have := hQ 0 1 (by omega) (by omega) (by omega)
                have := hQ 0 3 (by omega) (by omega) (by omega)
                omega
              · have := hQ 0 1 (by omega) (by omega) (by omega)
                omega
    · -- `v` inside `L`, `L ∨ v` everything
      exfalso
      by_cases h2 : 1 ≤ a2
      · have e0 := H 0 c 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        have e1 := H 1 (1 - c) 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        have e2 := H 2 c 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        by_cases h1 : 3 ≤ a1
        · have e3 := H 3 (1 - c) 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
          omega
        · have e3 := H 0 (c + 2) 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
          omega
      · have e0 := H c 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        have e1 := H (c + 2) 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        have e2 := H (c + 4) 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        omega

/-- The antiperiod condition at every realizable quadruple. -/
def AntiAt (a1 a2 a3 a4 r c : Nat) : Prop :=
  ∀ p q s t, p ≤ a1 → q ≤ a2 → s ≤ a3 → t ≤ a4 → (p + q) % 2 = c →
    (a1 - p + q + (a3 - s) + t) % 3 ≠ (p + q + s + t) % 3 ∧
      ((a1 - p + q + (a3 - s) + t) % 3 = r % 3 ∨ (p + q + s + t) % 3 = r % 3)

/-- Two free coordinates outside both masks: three consecutive weights meet `r` once. -/
theorem anti_far {a1 a2 a3 a4 r c : Nat} (H : AntiAt a1 a2 a3 a4 r c) (hu : 1 ≤ a1 + a2)
    (hc : c ≤ 1) (h4 : 2 ≤ a4) : False := by
  obtain ⟨p0, q0, hp0, hq0, _, _, hpq0⟩ := base_point hu hc
  have e0 := (H p0 q0 0 0 hp0 hq0 (by omega) (by omega) hpq0).2
  have e1 := (H p0 q0 0 1 hp0 hq0 (by omega) (by omega) hpq0).2
  have e2 := (H p0 q0 0 2 hp0 hq0 (by omega) h4 hpq0).2
  omega

/-- A single shifted coordinate: some point and its shift both miss `r`. -/
theorem anti_single {a1 a2 a3 a4 r c : Nat} (H : AntiAt a1 a2 a3 a4 r c)
    (hn : 6 ≤ a1 + a2 + a3 + a4) (heven : a1 % 2 = 0) (hc : c ≤ 1) (h4 : a4 ≤ 1)
    (hw1 : a1 + a3 = 1) : False := by
  by_cases h41 : a4 = 1
  · have e0 := (H 0 c 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).2
    have e1 := (H 0 c 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)).2
    have e2 := (H 0 (c + 2) 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).2
    have e3 := (H 0 (c + 2) 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)).2
    omega
  · have e0 := (H 0 c 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).2
    have e1 := (H 0 (c + 2) 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).2
    have e2 := (H 0 (c + 4) 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).2
    omega

/-- Otherwise some realizable point keeps its weight residue under the shift. -/
theorem anti_equal {a1 a2 a3 a4 r c : Nat} (H : AntiAt a1 a2 a3 a4 r c)
    (hn : 6 ≤ a1 + a2 + a3 + a4) (heven : a1 % 2 = 0) (hu : 1 ≤ a1 + a2) (hc : c ≤ 1)
    (h4 : a4 ≤ 1) (hw2 : 2 ≤ a1 + a3) : False := by
  by_cases h2 : 1 ≤ a2
  · by_cases h1 : 2 ≤ a1
    · rcases mod3_cases (a1 + a3) with hx | hx | hx
      · exact (H 0 c 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      · exact (H 2 c 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      · exact (H 1 ((c + 1) % 2) 0 0 (by omega) (by omega) (by omega) (by omega)
          (by omega)).1 (by omega)
    · rcases mod3_cases (a1 + a3) with hx | hx | hx
      · exact (H 0 c 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      · exact (H 0 c 2 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      · exact (H 0 c 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
  · -- `q = 0`, `p ≡ c`: the shift keeps the residue iff `p + s ≡ 2(a₁ + a₃)`
    by_cases h3 : 2 ≤ a3
    · rcases mod3_cases (a1 + a3 + c) with hx | hx | hx
      · exact (H c 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      · exact (H c 0 2 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      · exact (H c 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
    · by_cases h3' : a3 = 1
      · rcases mod3_cases (a1 + a3 + c) with hx | hx | hx
        · exact (H c 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
        · exact (H (c + 2) 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1
            (by omega)
        · exact (H c 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      · rcases mod3_cases (a1 + a3 + c) with hx | hx | hx
        · exact (H c 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
        · exact (H (c + 2) 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1
            (by omega)
        · exact (H (c + 4) 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)).1
            (by omega)

/-- **No antiperiods, arithmetically.** -/
theorem antiperiod_arith {a1 a2 a3 a4 r c : Nat} (hn : 6 ≤ a1 + a2 + a3 + a4)
    (heven : a1 % 2 = 0) (hw : 1 ≤ a1 + a3) (hu : 1 ≤ a1 + a2) (hc : c ≤ 1)
    (H0 : ∀ p q s t, p ≤ a1 → q ≤ a2 → s ≤ a3 → t ≤ a4 → (p + q) % 2 = c →
      ((a1 - p + q + (a3 - s) + t) % 3 = r % 3 ↔ ¬ (p + q + s + t) % 3 = r % 3)) : False := by
  have H : AntiAt a1 a2 a3 a4 r c :=
    fun p q s t hp hq hs ht hpq => anti_key (H0 p q s t hp hq hs ht hpq)
  by_cases h4 : 2 ≤ a4
  · exact anti_far H hu hc h4
  · by_cases hw1 : a1 + a3 = 1
    · exact anti_single H hn heven hc (by omega) hw1
    · exact anti_equal H hn heven hu hc (by omega) (by omega)

theorem pc_pos {n : Nat} {P : Nat → Bool} {i : Nat} (hi : i < n) (hP : P i = true) :
    1 ≤ popcountBelow n P := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [pc_succ]
      by_cases hin : i = n
      · subst hin
        rw [hP]
        simp [bn]
      · have := ih (by omega)
        omega

theorem pc_zero {n : Nat} {P : Nat → Bool} (h : popcountBelow n P = 0) :
    ∀ i, i < n → P i = false := by
  intro i hi
  cases hP : P i
  · rfl
  · have := pc_pos hi hP
    omega

theorem pc_one {n : Nat} {P : Nat → Bool} (h : popcountBelow n P = 1) :
    ∃ a, a < n ∧ P a = true ∧ ∀ i, i < n → P i = true → i = a := by
  induction n with
  | zero => simp [popcountBelow] at h
  | succ n ih =>
      rw [pc_succ] at h
      cases hPn : P n
      · rw [hPn] at h
        simp only [bn, Bool.false_eq_true, ite_false, Nat.add_zero] at h
        obtain ⟨a, ha, hPa, huniq⟩ := ih h
        refine ⟨a, by omega, hPa, fun i hi hPi => ?_⟩
        by_cases hin : i = n
        · subst hin
          rw [hPn] at hPi
          cases hPi
        · exact huniq i (by omega) hPi
      · rw [hPn] at h
        simp only [bn, ite_true] at h
        have h0 : popcountBelow n P = 0 := by omega
        refine ⟨n, by omega, hPn, fun i hi hPi => ?_⟩
        by_cases hin : i = n
        · exact hin
        · rw [pc_zero h0 i (by omega)] at hPi
          cases hPi

theorem pc_two {n : Nat} {P : Nat → Bool} (h : popcountBelow n P = 2) :
    ∃ a b, a < n ∧ b < n ∧ a ≠ b ∧ P a = true ∧ P b = true ∧
      ∀ i, i < n → P i = true → i = a ∨ i = b := by
  induction n with
  | zero => simp [popcountBelow] at h
  | succ n ih =>
      rw [pc_succ] at h
      cases hPn : P n
      · rw [hPn] at h
        simp only [bn, Bool.false_eq_true, ite_false, Nat.add_zero] at h
        obtain ⟨a, b, ha, hb, hab, hPa, hPb, huniq⟩ := ih h
        refine ⟨a, b, by omega, by omega, hab, hPa, hPb, fun i hi hPi => ?_⟩
        by_cases hin : i = n
        · subst hin
          rw [hPn] at hPi
          cases hPi
        · exact huniq i (by omega) hPi
      · rw [hPn] at h
        simp only [bn, ite_true] at h
        obtain ⟨a, ha, hPa, huniq⟩ := pc_one (show popcountBelow n P = 1 by omega)
        refine ⟨a, n, by omega, by omega, by omega, hPa, hPn, fun i hi hPi => ?_⟩
        by_cases hin : i = n
        · exact Or.inr hin
        · exact Or.inl (huniq i (by omega) hPi)

theorem decide_eq_not_decide {A B : Prop} [Decidable A] [Decidable B]
    (h : decide A = !decide B) : A ↔ ¬ B := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB] at h ⊢

theorem hyperplane_shift {n r : Nat} (hn : 6 ≤ n) (hσ : (n + r) % 3 ≠ 0) {L v : Nat → Bool}
    {c e : Bool} (hL : ∃ i, i < n ∧ L i = true) (hv : ∃ i, i < n ∧ v i = true)
    (hLv : dot n L v = false)
    (h : ∀ x, dot n L x = c → MOD 3 r n (flipBelow n v x) = xor (MOD 3 r n x) e) :
    e = false ∧
      ((∃ a b, a < n ∧ b < n ∧ a ≠ b ∧ (∀ i, i < n → L i = (decide (i = a) || decide (i = b))) ∧
          (∀ i, i < n → v i = (decide (i = a) || decide (i = b))) ∧ c = true) ∨
        (∃ a, a < n ∧ (∀ i, i < n → L i = decide (i = a)) ∧ (∀ i, i < n → v i = !decide (i = a)) ∧
          (bn c + 1) % 3 = (n + r) % 3)) := by
  obtain ⟨a1, ha1⟩ : ∃ a1, popcountBelow n (fun i => L i && v i) = a1 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, popcountBelow n (fun i => L i && !v i) = a2 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, popcountBelow n (fun i => !L i && v i) = a3 := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ a4, popcountBelow n (fun i => !L i && !v i) = a4 := ⟨_, rfl⟩
  have hsum : a1 + a2 + a3 + a4 = n := by
    have h4 := pc_four n L v (fun _ => true)
    rw [pc_true] at h4
    simp only [Bool.and_true] at h4
    omega
  have heven : a1 % 2 = 0 := by
    rw [dot_parity, ha1] at hLv
    have hodd : ¬ a1 % 2 = 1 := fun h1 => by
      rw [decide_eq_true h1] at hLv
      cases hLv
    omega
  have hw : 1 ≤ a1 + a3 := by
    obtain ⟨i, hi, hvi⟩ := hv
    cases hLi : L i
    · have := pc_pos (P := fun i => !L i && v i) hi (by simp [hLi, hvi])
      omega
    · have := pc_pos (P := fun i => L i && v i) hi (by simp [hLi, hvi])
      omega
  have hu : 1 ≤ a1 + a2 := by
    obtain ⟨i, hi, hLi⟩ := hL
    cases hvi : v i
    · have := pc_pos (P := fun i => L i && !v i) hi (by simp [hLi, hvi])
      omega
    · have := pc_pos (P := fun i => L i && v i) hi (by simp [hLi, hvi])
      omega
  -- the condition on every realizable quadruple
  have hcond : ∀ p q s t, p ≤ a1 → q ≤ a2 → s ≤ a3 → t ≤ a4 → (p + q) % 2 = bn c →
      decide ((a1 - p + q + (a3 - s) + t) % 3 = r % 3) =
        xor (decide ((p + q + s + t) % 3 = r % 3)) e := by
    intro p q s t hp hq hs ht hpq
    obtain ⟨hdot, hW, hW'⟩ := realize n L v (p := p) (q := q) (s := s) (t := t)
      (by rw [ha1]; exact hp) (by rw [ha2]; exact hq) (by rw [ha3]; exact hs)
      (by rw [ha4]; exact ht)
    have hx : dot n L (mk n L v p q s t) = c := by
      rw [hdot]
      cases c
      · simp only [bn, Bool.false_eq_true, ite_false] at hpq
        simp [hpq]
      · simp only [bn, ite_true] at hpq
        simp [hpq]
    have := h _ hx
    unfold MOD at this
    rw [hW, hW', ha1, ha3] at this
    exact this
  have hc1 : bn c ≤ 1 := bn_le c
  cases e
  · refine ⟨rfl, ?_⟩
    have H : ∀ p q s t, p ≤ a1 → q ≤ a2 → s ≤ a3 → t ≤ a4 → (p + q) % 2 = bn c →
        ((a1 - p + q + (a3 - s) + t) % 3 = r % 3 ↔ (p + q + s + t) % 3 = r % 3) := by
      intro p q s t hp hq hs ht hpq
      have := hcond p q s t hp hq hs ht hpq
      rw [Bool.xor_false] at this
      exact decide_eq_decide.mp this
    rcases period_arith (by omega) (by rw [hsum]; exact hσ) heven hw hu hc1 H with
      ⟨e1, e2, e3, ec⟩ | ⟨e1, e2, e4, ec⟩
    · -- `L = v = e_a + e_b`
      left
      obtain ⟨a, b, ha, hb, hab, hPa, hPb, huniq⟩ := pc_two (show popcountBelow n
        (fun i => L i && v i) = 2 by rw [ha1, e1])
      have z2 := pc_zero (show popcountBelow n (fun i => L i && !v i) = 0 by rw [ha2, e2])
      have z3 := pc_zero (show popcountBelow n (fun i => !L i && v i) = 0 by rw [ha3, e3])
      have hcT : c = true := by
        cases c
        · simp [bn] at ec
        · rfl
      refine ⟨a, b, ha, hb, hab, fun i hi => ?_, fun i hi => ?_, hcT⟩
      · by_cases hiab : i = a ∨ i = b
        · rcases hiab with rfl | rfl
          · simp only [Bool.and_eq_true] at hPa
            simp [hPa.1]
          · simp only [Bool.and_eq_true] at hPb
            simp [hPb.1]
        · have hn1 : (L i && v i) = false := by
            cases hq : (L i && v i)
            · rfl
            · exact absurd (huniq i hi hq) hiab
          have hn2 := z2 i hi
          simp only [not_or] at hiab
          simp only [hiab.1, hiab.2, decide_false, Bool.or_false]
          cases hLi : L i <;> cases hvi : v i <;> simp_all
      · by_cases hiab : i = a ∨ i = b
        · rcases hiab with rfl | rfl
          · simp only [Bool.and_eq_true] at hPa
            simp [hPa.2]
          · simp only [Bool.and_eq_true] at hPb
            simp [hPb.2]
        · have hn1 : (L i && v i) = false := by
            cases hq : (L i && v i)
            · rfl
            · exact absurd (huniq i hi hq) hiab
          have hn3 := z3 i hi
          simp only [not_or] at hiab
          simp only [hiab.1, hiab.2, decide_false, Bool.or_false]
          cases hLi : L i <;> cases hvi : v i <;> simp_all
    · -- `L = e_a`, `v = 𝟏 + e_a`
      right
      obtain ⟨a, ha, hPa, huniq⟩ := pc_one (show popcountBelow n
        (fun i => L i && !v i) = 1 by rw [ha2, e2])
      have z1 := pc_zero (show popcountBelow n (fun i => L i && v i) = 0 by rw [ha1, e1])
      have z4 := pc_zero (show popcountBelow n (fun i => !L i && !v i) = 0 by rw [ha4, e4])
      refine ⟨a, ha, fun i hi => ?_, fun i hi => ?_, by rw [← hsum]; exact ec⟩
      · by_cases hia : i = a
        · subst hia
          simp only [Bool.and_eq_true] at hPa
          simp [hPa.1]
        · have hn2 : (L i && !v i) = false := by
            cases hq : (L i && !v i)
            · rfl
            · exact absurd (huniq i hi hq) hia
          have hn1 := z1 i hi
          simp only [hia, decide_false]
          cases hLi : L i <;> cases hvi : v i <;> simp_all
      · by_cases hia : i = a
        · subst hia
          simp only [Bool.and_eq_true] at hPa
          simpa using hPa.2
        · have hn2 : (L i && !v i) = false := by
            cases hq : (L i && !v i)
            · rfl
            · exact absurd (huniq i hi hq) hia
          have hn1 := z1 i hi
          have hn4 := z4 i hi
          simp only [hia, decide_false, Bool.not_false]
          cases hLi : L i <;> cases hvi : v i <;> simp_all
  · exfalso
    have H : ∀ p q s t, p ≤ a1 → q ≤ a2 → s ≤ a3 → t ≤ a4 → (p + q) % 2 = bn c →
        ((a1 - p + q + (a3 - s) + t) % 3 = r % 3 ↔ ¬ (p + q + s + t) % 3 = r % 3) := by
      intro p q s t hp hq hs ht hpq
      have := hcond p q s t hp hq hs ht hpq
      rw [Bool.xor_true] at this
      exact decide_eq_not_decide this
    exact antiperiod_arith (by omega) heven hw hu hc1 H

end KnuthHyperplane
