import KnuthConjecture.Small.L4R1Complete

set_option autoImplicit false
namespace L3StructuralLower
open L4GraphReducedMinimal
open L4MODGraphProfile

def bitN (b : Bool) : Nat := if b then 1 else 0

/-- `MOD 3 r 3` as a function of three bits. -/
def m3 (r : Nat) (a b c : Bool) : Bool :=
  decide ((bitN a + bitN b + bitN c) % 3 = r % 3)

theorem popcountBelow_three (x : Nat → Bool) :
    popcountBelow 3 x = bitN (x 0) + bitN (x 1) + bitN (x 2) := by
  simp only [popcountBelow, show List.range 3 = [0, 1, 2] from rfl,
    List.countP_cons, List.countP_nil, bitN]
  omega

/-- The point with coordinates `s, p, q` set to `c, u, v`. -/
def pt (s p : Nat) (c u v : Bool) : Nat → Bool :=
  fun k => if k = s then c else if k = p then u else v

theorem MOD_pt (r s p q : Nat) (hs : s < 3) (hp : p < 3) (hq : q < 3)
    (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q) (c u v : Bool) :
    MOD 3 r 3 (pt s p c u v) = m3 r c u v := by
  unfold MOD m3
  rw [popcountBelow_three]
  have hsum : bitN (pt s p c u v 0) + bitN (pt s p c u v 1) +
      bitN (pt s p c u v 2) = bitN c + bitN u + bitN v := by
    have hcases :
        (s = 0 ∧ p = 1 ∧ q = 2) ∨ (s = 0 ∧ p = 2 ∧ q = 1) ∨
        (s = 1 ∧ p = 0 ∧ q = 2) ∨ (s = 1 ∧ p = 2 ∧ q = 0) ∨
        (s = 2 ∧ p = 0 ∧ q = 1) ∨ (s = 2 ∧ p = 1 ∧ q = 0) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [pt] <;> omega
  rw [hsum]

theorem pt_s (s p : Nat) (c u v : Bool) : pt s p c u v s = c := by
  simp [pt]

theorem pt_p (s p : Nat) (hsp : s ≠ p) (c u v : Bool) : pt s p c u v p = u := by
  simp [pt, Ne.symm hsp]

theorem pt_q (s p q : Nat) (hsq : s ≠ q) (hpq : p ≠ q) (c u v : Bool) :
    pt s p c u v q = v := by
  simp [pt, Ne.symm hsq, Ne.symm hpq]

/-- Flipping `u` changes `m3 r c u v` for a suitable `v`. -/
theorem m3_sens_u (r : Nat) (hr : r < 3) (c : Bool) :
    ∃ v, m3 r c false v ≠ m3 r c true v := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl <;> cases c
  · exact ⟨false, by decide⟩
  · exact ⟨true, by decide⟩
  · exact ⟨false, by decide⟩
  · exact ⟨false, by decide⟩
  · exact ⟨true, by decide⟩
  · exact ⟨false, by decide⟩

theorem m3_comm_uv (r : Nat) (c u v : Bool) : m3 r c u v = m3 r c v u := by
  unfold m3
  rw [show bitN c + bitN u + bitN v = bitN c + bitN v + bitN u by omega]

theorem m3_sens_v (r : Nat) (hr : r < 3) (c : Bool) :
    ∃ u, m3 r c u false ≠ m3 r c u true := by
  obtain ⟨v, hv⟩ := m3_sens_u r hr c
  exact ⟨v, by rw [m3_comm_uv r c v false, m3_comm_uv r c v true]; exact hv⟩

/-- Weights `0` and `1` of `(u, v)` are separated by some `c`. -/
theorem m3_sep01 (r : Nat) (hr : r < 3) :
    ∃ c, m3 r c false false ≠ m3 r c true false := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨false, by decide⟩
  · exact ⟨false, by decide⟩
  · exact ⟨true, by decide⟩

/-- Weights `1` and `2` are separated by some `c`. -/
theorem m3_sep12 (r : Nat) (hr : r < 3) :
    ∃ c, m3 r c true false ≠ m3 r c true true := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨true, by decide⟩
  · exact ⟨false, by decide⟩
  · exact ⟨false, by decide⟩

/-- Weights `0` and `2` are separated by some `c`. -/
theorem m3_sep02 (r : Nat) (hr : r < 3) :
    ∃ c, m3 r c false false ≠ m3 r c true true := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨false, by decide⟩
  · exact ⟨true, by decide⟩
  · exact ⟨false, by decide⟩

/-- XOR of the four values of a two-input function. -/
def xor4 (g : Bool → Bool → Bool) : Bool :=
  xor (xor (g false false) (g false true)) (xor (g true false) (g true true))

/-- For `r = 1, 2` exactly three of the eight points have weight `≡ r`, so the
    XOR over all eight points (the cubic coefficient) is `1`. -/
theorem m3_xor8 (r : Nat) (hr : r = 1 ∨ r = 2) :
    xor (xor4 (m3 r false)) (xor4 (m3 r true)) = true := by
  rcases hr with rfl | rfl <;> decide

theorem coreA_bool (r : Nat) (hr : r < 3)
    (σ : Bool → Bool → Bool) (T : Bool → Bool → Bool)
    (h : ∀ c u v, m3 r c u v = σ c (T u v)) : False := by
  have hsame : ∀ u v u' v', T u v = T u' v' → ∀ c, m3 r c u v = m3 r c u' v' := by
    intro u v u' v' hT c
    rw [h, h, hT]
  by_cases h01 : T false false = T true false
  · obtain ⟨c, hc⟩ := m3_sep01 r hr
    exact hc (hsame _ _ _ _ h01 c)
  · by_cases h12 : T true false = T true true
    · obtain ⟨c, hc⟩ := m3_sep12 r hr
      exact hc (hsame _ _ _ _ h12 c)
    · have h02 : T false false = T true true := by
        cases h0 : T false false <;> cases h1 : T true false <;>
          cases h2 : T true true <;> simp_all
      obtain ⟨c, hc⟩ := m3_sep02 r hr
      exact hc (hsame _ _ _ _ h02 c)

theorem xor4_bij (T : Bool → Bool → Bool) (σ α β : Bool → Bool)
    (hσ : σ false ≠ σ true) (hα : α false ≠ α true) (hβ : β false ≠ β true) :
    xor4 (fun u v => σ (T (α u) (β v))) = xor4 T := by
  have hσ' : (σ false = false ∧ σ true = true) ∨ (σ false = true ∧ σ true = false) := by
    cases h0 : σ false <;> cases h1 : σ true <;> simp_all
  have hα' : (α false = false ∧ α true = true) ∨ (α false = true ∧ α true = false) := by
    cases h0 : α false <;> cases h1 : α true <;> simp_all
  have hβ' : (β false = false ∧ β true = true) ∨ (β false = true ∧ β true = false) := by
    cases h0 : β false <;> cases h1 : β true <;> simp_all
  obtain ⟨k, hσt⟩ : ∃ k, ∀ t, σ t = xor t k := by
    refine ⟨σ false, fun t => ?_⟩
    rcases hσ' with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> cases t <;> simp [h0, h1]
  simp only [xor4, hσt]
  rcases hα' with ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ <;>
    rcases hβ' with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ <;>
    simp only [ha0, ha1, hb0, hb1] <;>
    cases T false false <;> cases T false true <;> cases T true false <;>
    cases T true true <;> cases k <;> rfl

theorem coreB_bool (r : Nat) (hr : r = 1 ∨ r = 2)
    (σ α β : Bool → Bool → Bool) (T : Bool → Bool → Bool)
    (h : ∀ c u v, m3 r c u v = σ c (T (α c u) (β c v))) : False := by
  have hr3 : r < 3 := by omega
  have hrow : ∀ c, xor4 (m3 r c) = xor4 T := by
    intro c
    have hα : α c false ≠ α c true := by
      intro hEq
      obtain ⟨v, hv⟩ := m3_sens_u r hr3 c
      apply hv
      rw [h, h, hEq]
    have hβ : β c false ≠ β c true := by
      intro hEq
      obtain ⟨u, hu⟩ := m3_sens_v r hr3 c
      apply hu
      rw [h, h, hEq]
    have hσ : σ c false ≠ σ c true := by
      intro hEq
      obtain ⟨v, hv⟩ := m3_sens_u r hr3 c
      apply hv
      rw [h, h]
      cases T (α c false) (β c v) <;> cases T (α c true) (β c v) <;> simp [hEq]
    have hfun : m3 r c = fun u v => σ c (T (α c u) (β c v)) := by
      funext u v
      exact h c u v
    rw [hfun]
    exact xor4_bij T (σ c) (α c) (β c) hσ hα hβ
  have h8 := m3_xor8 r hr
  rw [hrow false, hrow true] at h8
  simp at h8

theorem coreA (r : Nat) (hr : r < 3) (s p q : Nat)
    (hs : s < 3) (hp : p < 3) (hq : q < 3) (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q)
    (σ : Bool → Bool → Bool) (T : Bool → Bool → Bool)
    (h : ∀ x, MOD 3 r 3 x = σ (x s) (T (x p) (x q))) : False := by
  apply coreA_bool r hr σ T
  intro c u v
  have hx := h (pt s p c u v)
  rw [MOD_pt r s p q hs hp hq hsp hsq hpq, pt_s, pt_p s p hsp,
    pt_q s p q hsq hpq] at hx
  exact hx

theorem coreB (r : Nat) (hr : r = 1 ∨ r = 2) (s p q : Nat)
    (hs : s < 3) (hp : p < 3) (hq : q < 3) (hsp : s ≠ p) (hsq : s ≠ q) (hpq : p ≠ q)
    (σ α β : Bool → Bool → Bool) (T : Bool → Bool → Bool)
    (h : ∀ x, MOD 3 r 3 x = σ (x s) (T (α (x s) (x p)) (β (x s) (x q)))) : False := by
  apply coreB_bool r hr σ α β T
  intro c u v
  have hx := h (pt s p c u v)
  rw [MOD_pt r s p q hs hp hq hsp hsq hpq, pt_s, pt_p s p hsp,
    pt_q s p q hsq hpq] at hx
  exact hx

/-- A function of two coordinates cannot be `MOD 3 r 3`. -/
theorem missing_coord (r : Nat) (hr : r < 3) (a b : Nat)
    (ha : a < 3) (hb : b < 3) (hab : a ≠ b) (G : Bool → Bool → Bool)
    (h : ∀ x, MOD 3 r 3 x = G (x a) (x b)) : False :=
  coreA r hr (3 - a - b) a b (by omega) ha hb (by omega) (by omega) hab
    (fun _ t => t) G h

/-- Gate 1 reads gate 0 and an input, gate 2 reads gate 1 and an input. -/
theorem serial_impossible (r : Nat) (hr : r = 1 ∨ r = 2) (a b w v : Nat)
    (ha : a < 3) (hb : b < 3) (hw : w < 3) (hv : v < 3) (hab : a ≠ b)
    (R Q P : Bool → Bool → Bool)
    (h : ∀ x, MOD 3 r 3 x = P (Q (R (x a) (x b)) (x w)) (x v)) : False := by
  have hr3 : r < 3 := by omega
  have hwc : w = a ∨ w = b ∨ w = 3 - a - b := by omega
  have hvc : v = a ∨ v = b ∨ v = 3 - a - b := by omega
  rcases hwc with hw' | hw' | hw' <;> rcases hvc with hv' | hv' | hv'
  · rw [hw', hv'] at h
    exact missing_coord r hr3 a b ha hb hab (fun u t => P (Q (R u t) u) u) h
  · rw [hw', hv'] at h
    exact missing_coord r hr3 a b ha hb hab (fun u t => P (Q (R u t) u) t) h
  · rw [hw'] at h
    exact coreA r hr3 v a b hv ha hb (by omega) (by omega) hab
      (fun c y => P y c) (fun u t => Q (R u t) u) h
  · rw [hw', hv'] at h
    exact missing_coord r hr3 a b ha hb hab (fun u t => P (Q (R u t) t) u) h
  · rw [hw', hv'] at h
    exact missing_coord r hr3 a b ha hb hab (fun u t => P (Q (R u t) t) t) h
  · rw [hw'] at h
    exact coreA r hr3 v a b hv ha hb (by omega) (by omega) hab
      (fun c y => P y c) (fun u t => Q (R u t) t) h
  · rw [hv'] at h
    exact coreB r hr a b w ha hb hw hab (by omega) (by omega)
      (fun c y => P y c) (fun c t => R c t) (fun _ t => t) Q h
  · rw [hv'] at h
    exact coreB r hr b a w hb ha hw (Ne.symm hab) (by omega) (by omega)
      (fun c y => P y c) (fun c t => R t c) (fun _ t => t) Q h
  · rw [hv', ← hw'] at h
    exact coreA r hr3 w a b hw ha hb (by omega) (by omega) hab
      (fun c y => P (Q y c) c) R h

/-- Gate 1 reads gate 0 and an input, gate 2 reads gate 1 and gate 0. -/
theorem diamond_impossible (r : Nat) (hr : r < 3) (a b w : Nat)
    (ha : a < 3) (hb : b < 3) (hw : w < 3) (hab : a ≠ b)
    (R Q P : Bool → Bool → Bool)
    (h : ∀ x, MOD 3 r 3 x = P (Q (R (x a) (x b)) (x w)) (R (x a) (x b))) : False := by
  have hwc : w = a ∨ w = b ∨ w = 3 - a - b := by omega
  rcases hwc with hw' | hw' | hw'
  · rw [hw'] at h
    exact missing_coord r hr a b ha hb hab (fun u t => P (Q (R u t) u) (R u t)) h
  · rw [hw'] at h
    exact missing_coord r hr a b ha hb hab (fun u t => P (Q (R u t) t) (R u t)) h
  · exact coreA r hr w a b hw ha hb (by omega) (by omega) hab
      (fun c y => P (Q y c) y) R h

/-- Gate 1 reads two inputs, gate 2 reads gate 1 and gate 0. -/
theorem independent_impossible (r : Nat) (hr : r = 1 ∨ r = 2) (a b c d : Nat)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (hab : a ≠ b) (hcd : c ≠ d)
    (R Q P : Bool → Bool → Bool)
    (h : ∀ x, MOD 3 r 3 x = P (Q (x c) (x d)) (R (x a) (x b))) : False := by
  have hr3 : r < 3 := by omega
  have hcc : c = a ∨ c = b ∨ c = 3 - a - b := by omega
  have hdc : d = a ∨ d = b ∨ d = 3 - a - b := by omega
  rcases hcc with hc' | hc' | hc' <;> rcases hdc with hd' | hd' | hd'
  · omega
  · rw [hc', hd'] at h
    exact missing_coord r hr3 a b ha hb hab (fun u t => P (Q u t) (R u t)) h
  · rw [hc'] at h
    exact coreB r hr a b d ha hb hd hab (by omega) (by omega)
      (fun _ y => y) (fun s t => R s t) (fun s t => Q s t) (fun u t => P t u) h
  · rw [hc', hd'] at h
    exact missing_coord r hr3 a b ha hb hab (fun u t => P (Q t u) (R u t)) h
  · omega
  · rw [hc'] at h
    exact coreB r hr b a d hb ha hd (Ne.symm hab) (by omega) (by omega)
      (fun _ y => y) (fun s t => R t s) (fun s t => Q s t) (fun u t => P t u) h
  · rw [hd'] at h
    exact coreB r hr a b c ha hb hc hab (by omega) (by omega)
      (fun _ y => y) (fun s t => R s t) (fun s t => Q t s) (fun u t => P t u) h
  · rw [hd'] at h
    exact coreB r hr b a c hb ha hc (Ne.symm hab) (by omega) (by omega)
      (fun _ y => y) (fun s t => R t s) (fun s t => Q t s) (fun u t => P t u) h
  · omega

/-- Two gates: gate 1 reads gate 0 and an input. -/
theorem twoGate_impossible (r : Nat) (hr : r < 3) (a b w : Nat)
    (ha : a < 3) (hb : b < 3) (hw : w < 3) (hab : a ≠ b)
    (R G : Bool → Bool → Bool)
    (h : ∀ x, MOD 3 r 3 x = G (R (x a) (x b)) (x w)) : False := by
  have hwc : w = a ∨ w = b ∨ w = 3 - a - b := by omega
  rcases hwc with hw' | hw' | hw'
  · rw [hw'] at h
    exact missing_coord r hr a b ha hb hab (fun u t => G (R u t) u) h
  · rw [hw'] at h
    exact missing_coord r hr a b ha hb hab (fun u t => G (R u t) t) h
  · exact coreA r hr w a b hw ha hb (by omega) (by omega) hab
      (fun c y => G y c) R h

theorem m3_sens_c (r : Nat) (hr : r < 3) :
    ∃ u v, m3 r false u v ≠ m3 r true u v := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨false, false, by decide⟩
  · exact ⟨false, false, by decide⟩
  · exact ⟨true, false, by decide⟩

theorem MOD3_3_essential (r i : Nat) (hr : r < 3) (hi : i < 3) :
    ∃ x y : Nat → Bool,
      (∀ k, k ≠ i → x k = y k) ∧ MOD 3 r 3 x ≠ MOD 3 r 3 y := by
  obtain ⟨p, q, hp, hq, hip, hiq, hpq⟩ :
      ∃ p q, p < 3 ∧ q < 3 ∧ i ≠ p ∧ i ≠ q ∧ p ≠ q := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨u, v, huv⟩ := m3_sens_c r hr
  refine ⟨pt i p false u v, pt i p true u v, ?_, ?_⟩
  · intro k hk
    simp [pt, hk]
  · rw [MOD_pt r i p q hi hp hq hip hiq hpq, MOD_pt r i p q hi hp hq hip hiq hpq]
    exact huv

theorem MOD3_3_profile (r : Nat) (hr : r < 3) :
    GraphTargetProfile 3 (MOD 3 r 3) := by
  refine
    { not_const := ?_
      not_proj := ?_
      essential := fun i hi => MOD3_3_essential r i hr hi
      ignores_above := ?_ }
  · intro b
    obtain ⟨x, y, _hagree, hdiff⟩ := MOD3_3_essential r 0 hr (by omega)
    by_cases hx : MOD 3 r 3 x = b
    · exact ⟨y, fun hy => hdiff (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  · intro i s
    obtain ⟨j, hj, hij⟩ : ∃ j, j < 3 ∧ i ≠ j := by
      by_cases hi0 : i = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    obtain ⟨x, y, hagree, hdiff⟩ := MOD3_3_essential r j hr hj
    have hxy : x i = y i := hagree i hij
    by_cases hx : MOD 3 r 3 x = xor (x i) s
    · refine ⟨y, fun hy => hdiff ?_⟩
      rw [hx, hy, hxy]
    · exact ⟨x, hx⟩
  · intro i hi x b
    unfold MOD
    rw [popcountBelow_upd_ge 3 i hi b x]

/-- Operand facts for one gate of a length-minimal `MOD 3 r 3` circuit. -/
structure GateOk (g : GateDef) : Prop where
  lhs_nc : ∀ b, g.lhs ≠ .const b
  rhs_nc : ∀ b, g.rhs ≠ .const b
  ne : g.lhs ≠ g.rhs
  lhs_in : ∀ i, g.lhs = .inp i → i < 3
  rhs_in : ∀ i, g.rhs = .inp i → i < 3

theorem gateOk_of_mem {r : Nat} (hr : r < 3) {c : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 3) c) {g : GateDef} (hg : g ∈ c) :
    GateOk g := by
  obtain ⟨⟨p, hp⟩, rfl⟩ := List.get_of_mem hg
  have prof := MOD3_3_profile r hr
  have hnc := no_const_operand_of_lengthMinimal hmin prof hp
  have hin := no_extra_input_operand_of_lengthMinimal hmin prof hp
  exact
    { lhs_nc := fun b hb => hnc (Or.inl ⟨b, hb⟩)
      rhs_nc := fun b hb => hnc (Or.inr ⟨b, hb⟩)
      ne := no_duplicate_operand_of_lengthMinimal hmin prof hp
      lhs_in := hin.1
      rhs_in := hin.2 }

/-- A non-constant, in-range operand at position `k` is an input or an earlier gate. -/
theorem wire_cls (k : Nat) (w : Wire) (hok : wireRefOk k w)
    (hnc : ∀ b, w ≠ .const b) (hin : ∀ i, w = .inp i → i < 3) :
    (∃ i, i < 3 ∧ w = .inp i) ∨ (∃ j, j < k ∧ w = .gate j) := by
  cases w with
  | inp i => exact Or.inl ⟨i, hin i rfl, rfl⟩
  | gate j => exact Or.inr ⟨j, by simpa [wireRefOk] using hok, rfl⟩
  | const b => exact absurd rfl (hnc b)

/-- Every non-output gate of a length-minimal circuit has a reader. -/
theorem reader_of_live {r : Nat} {c : Circuit}
    (hmin : LengthMinimalFor (MOD 3 r 3) c) (p : Nat) (hp : p + 1 < c.length) :
    ∃ q, q < c.length ∧
      ((c.getD q GATE_DEFAULT).lhs = .gate p ∨ (c.getD q GATE_DEFAULT).rhs = .gate p) := by
  have hlive := gates_live_of_lengthMinimal hmin p hp
  unfold gateOutDeg at hlive
  obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos hlive
  rw [List.mem_filter] at hq
  refine ⟨q, List.mem_range.1 hq.1, ?_⟩
  simpa [refsGateB] using hq.2

/-- A gate reading two wires in some order is a two-input function of them. -/
theorem eval_two (fn : GateFn) (l r w1 w2 : Wire)
    (h : (l = w1 ∧ r = w2) ∨ (l = w2 ∧ r = w1)) :
    ∃ G : Bool → Bool → Bool, ∀ (x : Nat → Bool) (prior : List Bool),
      evalGate fn (getWire x prior l) (getWire x prior r) =
        G (getWire x prior w1) (getWire x prior w2) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨evalGate fn, fun _ _ => rfl⟩
  · exact ⟨fun u v => evalGate fn v u, fun _ _ => rfl⟩

theorem lengthMinimal_ge_three (r : Nat) (hr : r < 3) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 3) c) : 3 ≤ c.length := by
  have prof := MOD3_3_profile r hr
  apply Classical.byContradiction
  intro hlt
  match c, hmin, hlt with
  | [], hmin, _ =>
      obtain ⟨x, hx⟩ := prof.not_const false
      exact hx (by rw [← hmin.computes x]; rfl)
  | [g0], hmin, _ =>
      have hwf := hmin.wf
      simp only [WFFrom] at hwf
      obtain ⟨h0L, h0R, _⟩ := hwf
      have k0 := gateOk_of_mem hr hmin (g := g0) (by simp)
      rcases wire_cls 0 _ h0L k0.lhs_nc k0.lhs_in with ⟨a, ha, hL⟩ | ⟨j, hj, _⟩
      · rcases wire_cls 0 _ h0R k0.rhs_nc k0.rhs_in with ⟨b, hb, hR⟩ | ⟨j, hj, _⟩
        · have hab : a ≠ b := by
            intro hab
            exact k0.ne (by rw [hL, hR, hab])
          exact missing_coord r hr a b ha hb hab (evalGate g0.fn) (fun x => by
            rw [← hmin.computes x]
            show evalGate g0.fn (getWire x [] g0.lhs) (getWire x [] g0.rhs) = _
            rw [hL, hR]
            rfl)
        · omega
      · omega
  | [g0, g1], hmin, _ =>
      have hwf := hmin.wf
      simp only [WFFrom] at hwf
      obtain ⟨h0L, h0R, h1L, h1R, _⟩ := hwf
      have k0 := gateOk_of_mem hr hmin (g := g0) (by simp)
      have k1 := gateOk_of_mem hr hmin (g := g1) (by simp)
      obtain ⟨a, ha, hL0⟩ : ∃ a, a < 3 ∧ g0.lhs = .inp a := by
        rcases wire_cls 0 _ h0L k0.lhs_nc k0.lhs_in with h | ⟨j, hj, _⟩
        · exact h
        · omega
      obtain ⟨b, hb, hR0⟩ : ∃ b, b < 3 ∧ g0.rhs = .inp b := by
        rcases wire_cls 0 _ h0R k0.rhs_nc k0.rhs_in with h | ⟨j, hj, _⟩
        · exact h
        · omega
      have hab : a ≠ b := by
        intro hab
        exact k0.ne (by rw [hL0, hR0, hab])
      obtain ⟨q, hq, hread⟩ := reader_of_live hmin 0 (by simp)
      have hq' : q = 0 ∨ q = 1 := by simp at hq; omega
      have hg1 : g1.lhs = .gate 0 ∨ g1.rhs = .gate 0 := by
        rcases hq' with rfl | rfl
        · simp [hL0, hR0] at hread
        · simpa using hread
      -- the other operand of gate 1 is an input
      obtain ⟨w, hw, hshape⟩ : ∃ w, w < 3 ∧
          ((g1.lhs = .gate 0 ∧ g1.rhs = .inp w) ∨ (g1.lhs = .inp w ∧ g1.rhs = .gate 0)) := by
        rcases hg1 with hg | hg
        · rcases wire_cls 1 _ h1R k1.rhs_nc k1.rhs_in with ⟨w, hw, hR⟩ | ⟨j, hj, hR⟩
          · exact ⟨w, hw, Or.inl ⟨hg, hR⟩⟩
          · exact absurd (by rw [hg, hR]; congr 1; omega) k1.ne
        · rcases wire_cls 1 _ h1L k1.lhs_nc k1.lhs_in with ⟨w, hw, hL⟩ | ⟨j, hj, hL⟩
          · exact ⟨w, hw, Or.inr ⟨hL, hg⟩⟩
          · exact absurd (by rw [hg, hL]; congr 1; omega) k1.ne
      obtain ⟨G, hG⟩ := eval_two g1.fn g1.lhs g1.rhs (.gate 0) (.inp w) hshape
      exact twoGate_impossible r hr a b w ha hb hw hab (evalGate g0.fn) G (fun x => by
        rw [← hmin.computes x]
        show evalGate g1.fn (getWire x [evalGate g0.fn (getWire x [] g0.lhs)
          (getWire x [] g0.rhs)] g1.lhs) (getWire x [evalGate g0.fn (getWire x [] g0.lhs)
          (getWire x [] g0.rhs)] g1.rhs) = _
        rw [hG]
        simp [getWire, hL0, hR0])
  | _ :: _ :: _ :: _, _, hlt => simp at hlt

theorem lengthMinimal_ge_four (r : Nat) (hr : r = 1 ∨ r = 2) (c : Circuit)
    (hmin : LengthMinimalFor (MOD 3 r 3) c) : 4 ≤ c.length := by
  have hr3 : r < 3 := by omega
  have h3 := lengthMinimal_ge_three r hr3 c hmin
  apply Classical.byContradiction
  intro hlt
  match c, hmin, h3, hlt with
  | [g0, g1, g2], hmin, _, _ =>
      have hwf := hmin.wf
      simp only [WFFrom] at hwf
      obtain ⟨h0L, h0R, h1L, h1R, h2L, h2R, _⟩ := hwf
      have k0 := gateOk_of_mem hr3 hmin (g := g0) (by simp)
      have k1 := gateOk_of_mem hr3 hmin (g := g1) (by simp)
      have k2 := gateOk_of_mem hr3 hmin (g := g2) (by simp)
      obtain ⟨a, ha, hL0⟩ : ∃ a, a < 3 ∧ g0.lhs = .inp a := by
        rcases wire_cls 0 _ h0L k0.lhs_nc k0.lhs_in with h | ⟨j, hj, _⟩
        · exact h
        · omega
      obtain ⟨b, hb, hR0⟩ : ∃ b, b < 3 ∧ g0.rhs = .inp b := by
        rcases wire_cls 0 _ h0R k0.rhs_nc k0.rhs_in with h | ⟨j, hj, _⟩
        · exact h
        · omega
      have hab : a ≠ b := by
        intro hab
        exact k0.ne (by rw [hL0, hR0, hab])
      -- gate 1 is read, and only gate 2 can read it
      obtain ⟨q1, hq1, hread1⟩ := reader_of_live hmin 1 (by simp)
      have hg2 : g2.lhs = .gate 1 ∨ g2.rhs = .gate 1 := by
        have hq' : q1 = 0 ∨ q1 = 1 ∨ q1 = 2 := by simp at hq1; omega
        rcases hq' with rfl | rfl | rfl
        · simp [hL0, hR0] at hread1
        · rcases hread1 with h | h
          · simp at h
            rw [h] at h1L
            simp [wireRefOk] at h1L
          · simp at h
            rw [h] at h1R
            simp [wireRefOk] at h1R
        · simpa using hread1
      -- the other operand of gate 2
      obtain ⟨O, hO, hshape2⟩ : ∃ O : Wire,
          ((∃ v, v < 3 ∧ O = .inp v) ∨ O = .gate 0) ∧
          ((g2.lhs = .gate 1 ∧ g2.rhs = O) ∨ (g2.lhs = O ∧ g2.rhs = .gate 1)) := by
        rcases hg2 with hg | hg
        · refine ⟨g2.rhs, ?_, Or.inl ⟨hg, rfl⟩⟩
          rcases wire_cls 2 _ h2R k2.rhs_nc k2.rhs_in with h | ⟨j, hj, hR⟩
          · exact Or.inl h
          · have hj' : j = 0 ∨ j = 1 := by omega
            rcases hj' with rfl | rfl
            · exact Or.inr hR
            · exact absurd (hg.trans hR.symm) k2.ne
        · refine ⟨g2.lhs, ?_, Or.inr ⟨rfl, hg⟩⟩
          rcases wire_cls 2 _ h2L k2.lhs_nc k2.lhs_in with h | ⟨j, hj, hL⟩
          · exact Or.inl h
          · have hj' : j = 0 ∨ j = 1 := by omega
            rcases hj' with rfl | rfl
            · exact Or.inr hL
            · exact absurd (hL.trans hg.symm) k2.ne
      obtain ⟨P, hP⟩ := eval_two g2.fn g2.lhs g2.rhs (.gate 1) O hshape2
      -- semantic values of gates 0 and 1
      let V0 : (Nat → Bool) → Bool := fun x => evalGate g0.fn (x a) (x b)
      have hV0 : ∀ x, evalGate g0.fn (getWire x [] g0.lhs) (getWire x [] g0.rhs) = V0 x := by
        intro x
        simp [getWire, hL0, hR0, V0]
      let V1 : (Nat → Bool) → Bool := fun x =>
        evalGate g1.fn (getWire x [V0 x] g1.lhs) (getWire x [V0 x] g1.rhs)
      have hout : ∀ x, MOD 3 r 3 x =
          P (V1 x) (getWire x [V0 x, V1 x] O) := by
        intro x
        rw [← hmin.computes x]
        show evalGate g2.fn
          (getWire x [evalGate g0.fn (getWire x [] g0.lhs) (getWire x [] g0.rhs),
            evalGate g1.fn
              (getWire x [evalGate g0.fn (getWire x [] g0.lhs) (getWire x [] g0.rhs)] g1.lhs)
              (getWire x [evalGate g0.fn (getWire x [] g0.lhs) (getWire x [] g0.rhs)] g1.rhs)]
            g2.lhs)
          (getWire x [evalGate g0.fn (getWire x [] g0.lhs) (getWire x [] g0.rhs),
            evalGate g1.fn
              (getWire x [evalGate g0.fn (getWire x [] g0.lhs) (getWire x [] g0.rhs)] g1.lhs)
              (getWire x [evalGate g0.fn (getWire x [] g0.lhs) (getWire x [] g0.rhs)] g1.rhs)]
            g2.rhs) = _
        rw [hV0, hP]
        simp [getWire, V1]
      -- gate 1: gate 0 and an input, or two inputs
      have hcls1L := wire_cls 1 _ h1L k1.lhs_nc k1.lhs_in
      have hcls1R := wire_cls 1 _ h1R k1.rhs_nc k1.rhs_in
      have hg1 : (∃ w, w < 3 ∧
            ((g1.lhs = .gate 0 ∧ g1.rhs = .inp w) ∨ (g1.lhs = .inp w ∧ g1.rhs = .gate 0))) ∨
          (∃ c d, c < 3 ∧ d < 3 ∧ c ≠ d ∧ g1.lhs = .inp c ∧ g1.rhs = .inp d) := by
        rcases hcls1L with ⟨c, hc, hL⟩ | ⟨j, hj, hL⟩ <;>
          rcases hcls1R with ⟨d, hd, hR⟩ | ⟨j', hj', hR⟩
        · refine Or.inr ⟨c, d, hc, hd, ?_, hL, hR⟩
          intro hcd
          exact k1.ne (by rw [hL, hR, hcd])
        · have : j' = 0 := by omega
          subst this
          exact Or.inl ⟨c, hc, Or.inr ⟨hL, hR⟩⟩
        · have : j = 0 := by omega
          subst this
          exact Or.inl ⟨d, hd, Or.inl ⟨hL, hR⟩⟩
        · have : j = 0 := by omega
          have : j' = 0 := by omega
          subst j j'
          exact absurd (hL.trans hR.symm) k1.ne
      rcases hg1 with ⟨w, hw, hshape1⟩ | ⟨c, d, hc, hd, hcd, hL1, hR1⟩
      · obtain ⟨Q, hQ⟩ := eval_two g1.fn g1.lhs g1.rhs (.gate 0) (.inp w) hshape1
        have hV1 : ∀ x, V1 x = Q (V0 x) (x w) := by
          intro x
          simp only [V1]
          rw [hQ]
          simp [getWire]
        rcases hO with ⟨v, hv, rfl⟩ | rfl
        · exact serial_impossible r hr a b w v ha hb hw hv hab (evalGate g0.fn) Q P
            (fun x => by rw [hout x, hV1 x]; simp [getWire, V0])
        · exact diamond_impossible r hr3 a b w ha hb hw hab (evalGate g0.fn) Q P
            (fun x => by rw [hout x, hV1 x]; simp [getWire, V0])
      · have hV1 : ∀ x, V1 x = evalGate g1.fn (x c) (x d) := by
          intro x
          simp [V1, getWire, hL1, hR1]
        rcases hO with ⟨v, hv, rfl⟩ | rfl
        · -- gate 0 would be unread
          obtain ⟨q0, hq0, hread0⟩ := reader_of_live hmin 0 (by simp)
          have hq' : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 := by simp at hq0; omega
          rcases hq' with rfl | rfl | rfl
          · simp [hL0, hR0] at hread0
          · simp [hL1, hR1] at hread0
          · rcases hshape2 with ⟨hl, hr'⟩ | ⟨hl, hr'⟩ <;> simp [hl, hr'] at hread0
        · exact independent_impossible r hr a b c d ha hb hc hd hab hcd
            (evalGate g0.fn) (evalGate g1.fn) P
            (fun x => by rw [hout x, hV1 x]; simp [getWire, V0])
  | [], _, h3, _ => simp at h3
  | [_], _, h3, _ => simp at h3
  | [_, _], _, h3, _ => simp at h3
  | _ :: _ :: _ :: _ :: _, _, _, hlt => simp at hlt

/-- **`L(3,r) ≥ 3`** for every residue, without enumeration. -/
theorem lower_ge_three (r : Nat) (hr : r < 3) {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r 3 x) : 3 ≤ c.length := by
  obtain ⟨d, hmin, hle⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
  have := lengthMinimal_ge_three r hr d hmin
  omega

/-- **`L(3,1) ≥ 4` and `L(3,2) ≥ 4`**, without enumeration. -/
theorem lower_ge_four (r : Nat) (hr : r = 1 ∨ r = 2) {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 r 3 x) : 4 ≤ c.length := by
  obtain ⟨d, hmin, hle⟩ := L4R1Complete.exists_lengthMinimalFor_of_witness _ c hwf hcomp
  have := lengthMinimal_ge_four r hr d hmin
  omega

/-- Drop-in replacements for `L3Bridge.lower_r{0,1,2}_wf`. -/
theorem lower_r0_wf {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 0 3 x) : 3 ≤ c.length :=
  lower_ge_three 0 (by omega) hwf hcomp

theorem lower_r1_wf {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 1 3 x) : 4 ≤ c.length :=
  lower_ge_four 1 (Or.inl rfl) hwf hcomp

theorem lower_r2_wf {c : Circuit} (hwf : WFFrom 0 c)
    (hcomp : ∀ x, circuitOutput c x = MOD 3 2 3 x) : 4 ≤ c.length :=
  lower_ge_four 2 (Or.inr rfl) hwf hcomp

end L3StructuralLower
