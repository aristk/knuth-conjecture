import KnuthConjecture.Small.KnuthDeg4

set_option autoImplicit false
namespace KnuthF2
open KnuthShift KnuthDeg4 KnuthCofactorParity KnuthMenu KnuthMenuLemmas

def consBit (b : Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => b
  | i + 1 => x i

def cubeSum : Nat → ((Nat → Bool) → Int) → Int
  | 0, f => f (fun _ => false)
  | n + 1, f => cubeSum n (fun x => f (consBit false x)) +
      cubeSum n (fun x => f (consBit true x))

theorem cubeSum_congr (n : Nat) {f g : (Nat → Bool) → Int}
    (h : ∀ x, f x = g x) : cubeSum n f = cubeSum n g := by
  rw [show f = g from funext h]

theorem cubeSum_add (n : Nat) (f g : (Nat → Bool) → Int) :
    cubeSum n (fun x => f x + g x) = cubeSum n f + cubeSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [cubeSum, ih]; omega

theorem cubeSum_sub (n : Nat) (f g : (Nat → Bool) → Int) :
    cubeSum n (fun x => f x - g x) = cubeSum n f - cubeSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [cubeSum, ih]; omega

theorem cubeSum_mul (n : Nat) (c : Int) (f : (Nat → Bool) → Int) :
    cubeSum n (fun x => c * f x) = c * cubeSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [cubeSum, ih, Int.mul_add]

theorem cubeSum_const (n : Nat) (c : Int) : cubeSum n (fun _ => c) = 2 ^ n * c := by
  induction n with
  | zero => simp [cubeSum]
  | succ n ih =>
      simp only [cubeSum, ih, Int.pow_succ]
      rw [Int.mul_comm (2 ^ n) 2, Int.mul_assoc, Int.two_mul]

theorem dot_cons (n : Nat) (L x : Nat → Bool) (b : Bool) :
    dot (n + 1) L (consBit b x) = xor (L 0 && b) (dot n (fun i => L (i + 1)) x) := by
  induction n with
  | zero => simp [dot, consBit]
  | succ n ih =>
      change xor (dot (n + 1) L (consBit b x)) (L (n + 1) && x n) =
        xor (L 0 && b) (xor (dot n (fun i => L (i + 1)) x) (L (n + 1) && x n))
      rw [ih]
      cases L 0 && b <;> cases dot n (fun i => L (i + 1)) x <;>
        cases L (n + 1) && x n <;> rfl

def char (b : Bool) : Int := if b then -1 else 1
def bit (b : Bool) : Int := if b then 1 else 0

theorem cubeSum_char (n : Nat) (L : Nat → Bool) (s : Bool) :
    cubeSum n (fun x => char (xor (dot n L x) s)) =
      if ∀ i, i < n → L i = false then 2 ^ n * char s else 0 := by
  induction n generalizing L s with
  | zero => simp [cubeSum, dot, char]
  | succ n ih =>
      simp only [cubeSum, dot_cons, Bool.and_false, Bool.false_xor, Bool.and_true]
      have reassoc (x : Nat → Bool) :
          xor (xor (L 0) (dot n (fun i => L (i + 1)) x)) s =
            xor (dot n (fun i => L (i + 1)) x) (xor (L 0) s) := by
        cases L 0 <;> cases dot n (fun i => L (i + 1)) x <;> cases s <;> rfl
      simp only [reassoc, ih]
      have heq : (∀ i, i < n + 1 → L i = false) ↔
          L 0 = false ∧ ∀ i, i < n → L (i + 1) = false := by
        constructor
        · intro h; exact ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩
        · rintro ⟨h0, h⟩ i hi
          cases i with
          | zero => exact h0
          | succ i => exact h i (by omega)
      simp only [heq]
      by_cases ht : ∀ i, i < n → L (i + 1) = false
      · simp only [ite_eq_left ht]
        cases h0 : L 0 <;> cases s <;> simp [char, Int.pow_succ] <;>
          try rw [ite_eq_left ht]
        all_goals omega
      · simp [ht]

theorem cubeSum_char_zero (n : Nat) (L : Nat → Bool) (s : Bool)
    (h : ∃ i, i < n ∧ L i = true) :
    cubeSum n (fun x => char (xor (dot n L x) s)) = 0 := by
  rw [cubeSum_char, ite_eq_right]
  rintro hz
  obtain ⟨i, hi, ht⟩ := h
  rw [hz i hi] at ht
  cases ht

theorem dot_comm (n : Nat) (L x : Nat → Bool) : dot n L x = dot n x L := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dot, ih, Bool.and_comm]

def aff (L : Nat → Bool) (s : Bool) (x : Nat → Bool) : Bool := xor (dot 5 L x) s

theorem aff_xor (L M : Nat → Bool) (s t : Bool) (x : Nat → Bool) :
    xor (aff L s x) (aff M t x) = aff (fun i => xor (L i) (M i)) (xor s t) x := by
  simp only [aff, dot_xor]
  cases dot 5 L x <;> cases dot 5 M x <;> cases s <;> cases t <;> rfl

theorem popcount_cons (n : Nat) (b : Bool) (x : Nat → Bool) :
    popcountBelow (n + 1) (consBit b x) = bn b + popcountBelow n x := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
      rw [popcountBelow_succ, ih, popcountBelow_succ]
      simp only [consBit]
      exact Nat.add_assoc _ _ _

def modCount (n k : Nat) : Int :=
  cubeSum n (fun x => bit (decide ((popcountBelow n x + k) % 3 = 1)))

theorem modCount_zero (k : Nat) : modCount 0 k = bit (decide (k % 3 = 1)) := by
  simp [modCount, cubeSum, popcountBelow]

theorem modCount_succ (n k : Nat) : modCount (n + 1) k = modCount n k + modCount n (k + 1) := by
  simp [modCount, cubeSum, popcount_cons, bn, Nat.add_comm, Nat.add_left_comm]

theorem modCount_five : cubeSum 5 (fun x => bit (MOD 3 1 5 x)) = 10 := by
  change modCount 5 0 = 10
  simp [modCount_succ, modCount_zero, bit]

def Independent4 (M0 M1 M2 M3 : Nat → Bool) : Prop :=
  ∀ c0 c1 c2 c3, (∀ i, i < 5 → xorFourMasks c0 c1 c2 c3 M0 M1 M2 M3 i = false) →
    c0 = false ∧ c1 = false ∧ c2 = false ∧ c3 = false

theorem independent_char (M0 M1 M2 M3 : Nat → Bool) (hind : Independent4 M0 M1 M2 M3)
    (c0 c1 c2 c3 s : Bool) (hc : c0 = true ∨ c1 = true ∨ c2 = true ∨ c3 = true) :
    cubeSum 5 (fun x => char (aff (xorFourMasks c0 c1 c2 c3 M0 M1 M2 M3) s x)) = 0 := by
  apply cubeSum_char_zero
  apply Classical.byContradiction
  intro hn
  have hr : ∀ i, i < 5 → xorFourMasks c0 c1 c2 c3 M0 M1 M2 M3 i = false := by
    intro i hi
    cases he : xorFourMasks c0 c1 c2 c3 M0 M1 M2 M3 i with
    | false => rfl
    | true => exact (hn ⟨i, hi, he⟩).elim
  obtain ⟨h0, h1, h2, h3⟩ := hind c0 c1 c2 c3 hr
  simp [h0, h1, h2, h3] at hc

theorem bit_four_expansion (b0 b1 b2 b3 : Bool) :
    16 * bit ((b0 && b1) && (b2 && b3)) = 1 - char (b0) - char (b1) + char (xor (b0) (b1)) - char (b2) + char (xor (b0) (b2)) + char (xor (b1) (b2)) - char (xor (xor (b0) (b1)) (b2)) - char (b3) + char (xor (b0) (b3)) + char (xor (b1) (b3)) - char (xor (xor (b0) (b1)) (b3)) + char (xor (b2) (b3)) - char (xor (xor (b0) (b2)) (b3)) - char (xor (xor (b1) (b2)) (b3)) + char (xor (xor (xor (b0) (b1)) (b2)) (b3)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem bit_two_expansion (a b : Bool) :
    4 * bit (a && b) = 1 - char a - char b + char (xor a b) := by
  cases a <;> cases b <;> rfl

theorem affine_four_counts (M0 M1 M2 M3 : Nat → Bool)
    (hind : Independent4 M0 M1 M2 M3) (s0 s1 s2 s3 : Bool) :
    cubeSum 5 (fun x => bit (aff M0 s0 x && aff M1 s1 x)) = 8 ∧
    cubeSum 5 (fun x => bit (aff M2 s2 x && aff M3 s3 x)) = 8 ∧
    cubeSum 5 (fun x => bit ((aff M0 s0 x && aff M1 s1 x) &&
      (aff M2 s2 x && aff M3 s3 x))) = 2 := by
  have h1 : cubeSum 5 (fun x => char (aff M0 s0 x)) = 0 := by
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind true false false false (s0) (by simp)
  have h2 : cubeSum 5 (fun x => char (aff M1 s1 x)) = 0 := by
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind false true false false (s1) (by simp)
  have h3 : cubeSum 5 (fun x => char (xor (aff M0 s0 x) (aff M1 s1 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind true true false false (xor (s0) (s1)) (by simp)
  have h4 : cubeSum 5 (fun x => char (aff M2 s2 x)) = 0 := by
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind false false true false (s2) (by simp)
  have h5 : cubeSum 5 (fun x => char (xor (aff M0 s0 x) (aff M2 s2 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind true false true false (xor (s0) (s2)) (by simp)
  have h6 : cubeSum 5 (fun x => char (xor (aff M1 s1 x) (aff M2 s2 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind false true true false (xor (s1) (s2)) (by simp)
  have h7 : cubeSum 5 (fun x => char (xor (xor (aff M0 s0 x) (aff M1 s1 x)) (aff M2 s2 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind true true true false (xor (xor (s0) (s1)) (s2)) (by simp)
  have h8 : cubeSum 5 (fun x => char (aff M3 s3 x)) = 0 := by
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind false false false true (s3) (by simp)
  have h9 : cubeSum 5 (fun x => char (xor (aff M0 s0 x) (aff M3 s3 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind true false false true (xor (s0) (s3)) (by simp)
  have h10 : cubeSum 5 (fun x => char (xor (aff M1 s1 x) (aff M3 s3 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind false true false true (xor (s1) (s3)) (by simp)
  have h11 : cubeSum 5 (fun x => char (xor (xor (aff M0 s0 x) (aff M1 s1 x)) (aff M3 s3 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind true true false true (xor (xor (s0) (s1)) (s3)) (by simp)
  have h12 : cubeSum 5 (fun x => char (xor (aff M2 s2 x) (aff M3 s3 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind false false true true (xor (s2) (s3)) (by simp)
  have h13 : cubeSum 5 (fun x => char (xor (xor (aff M0 s0 x) (aff M2 s2 x)) (aff M3 s3 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind true false true true (xor (xor (s0) (s2)) (s3)) (by simp)
  have h14 : cubeSum 5 (fun x => char (xor (xor (aff M1 s1 x) (aff M2 s2 x)) (aff M3 s3 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind false true true true (xor (xor (s1) (s2)) (s3)) (by simp)
  have h15 : cubeSum 5 (fun x => char (xor (xor (xor (aff M0 s0 x) (aff M1 s1 x)) (aff M2 s2 x)) (aff M3 s3 x))) = 0 := by
    simp only [aff_xor]
    simpa only [aff, dot_xorFourMasks, dot_xor, Bool.true_and, Bool.false_and,
      Bool.xor_false, Bool.false_xor] using
      independent_char M0 M1 M2 M3 hind true true true true (xor (xor (xor (s0) (s1)) (s2)) (s3)) (by simp)
  have hpair01 := cubeSum_congr 5 (fun x => bit_two_expansion (aff M0 s0 x) (aff M1 s1 x))
  have hpair23 := cubeSum_congr 5 (fun x => bit_two_expansion (aff M2 s2 x) (aff M3 s3 x))
  have hfour := cubeSum_congr 5 (fun x => bit_four_expansion
    (aff M0 s0 x) (aff M1 s1 x) (aff M2 s2 x) (aff M3 s3 x))
  simp only [cubeSum_mul, cubeSum_add, cubeSum_sub, cubeSum_const,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] at hpair01 hpair23 hfour
  omega

theorem bit_complement (b : Bool) : bit (xor b true) = 1 - bit b := by
  cases b <;> rfl

theorem bit_and_complement (a b : Bool) :
    bit (a && xor b true) = bit a - bit (a && b) := by
  cases a <;> cases b <;> rfl

theorem bit_complement_and (a b : Bool) :
    bit (xor a true && b) = bit b - bit (a && b) := by
  cases a <;> cases b <;> rfl

/-- The balanced three-AND form cannot have ten true points on five inputs.
The uniform counts follow by character cancellation, not truth-table evaluation. -/
theorem balanced_false (M0 M1 M2 M3 : Nat → Bool)
    (hind : Independent4 M0 M1 M2 M3) (s0 s1 s2 s3 c0 c1 c2 : Bool)
    (he : ∀ x, MOD 3 1 5 x = xor
      (xor (aff M0 s0 x && aff M1 s1 x) c0 &&
       xor (aff M2 s2 x && aff M3 s3 x) c1) c2) : False := by
  obtain ⟨h01, h23, h0123⟩ := affine_four_counts M0 M1 M2 M3 hind s0 s1 s2 s3
  have hc := cubeSum_congr 5 (fun x => congrArg bit (he x))
  rw [modCount_five] at hc
  cases c0 <;> cases c1 <;> cases c2 <;>
    simp only [Bool.xor_false, bit_complement, bit_and_complement,
      bit_complement_and, cubeSum_sub,
      cubeSum_const, h01, h23, h0123] at hc <;> omega

theorem affine_false (L : Nat → Bool) (s : Bool)
    (he : ∀ x, MOD 3 1 5 x = aff L s x) : False := by
  have hb (b : Bool) : 2 * bit b = 1 - char b := by cases b <;> rfl
  have hsum := cubeSum_congr 5 (fun x => hb (aff L s x))
  have hc := cubeSum_congr 5 (fun x => congrArg bit (he x))
  rw [modCount_five] at hc
  simp only [cubeSum_mul, cubeSum_sub, cubeSum_const, aff, cubeSum_char] at hsum
  change 10 = cubeSum 5 (fun x => bit (xor (dot 5 L x) s)) at hc
  rw [← hc] at hsum
  split at hsum <;> cases s <;> simp [char] at hsum

theorem dot_unit (n i : Nat) (L : Nat → Bool) (hi : i < n) :
    dot n L (upd (fun _ => false) i true) = L i := by
  rw [dot_comm]
  have he : upd (fun _ => false) i true = (fun j => decide (j = i)) := by
    funext j; simp [upd]
  rw [he, dot_single_lt i L n hi]

theorem dot_upd (n i : Nat) (L x : Nat → Bool) (b : Bool) (hi : i < n) :
    dot n L (upd x i b) = xor (xor (dot n L x) (L i && x i)) (L i && b) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hin : i = n
      · subst i
        have he : dot n L (upd x n b) = dot n L x :=
          dot_congr _ _ _ _ (fun j hj => by simp [upd]; omega)
        rw [dot, he]
        simp only [upd, dot]
        cases dot n L x <;> cases L n <;> cases x n <;> cases b <;> rfl
      · rw [dot, ih (by omega)]
        have he : upd x i b n = x n := by simp [upd, Ne.symm hin]
        rw [he]
        simp only [dot]
        cases dot n L x <;> cases L i && x i <;> cases L i && b <;>
          cases L n && x n <;> rfl

/-- An even nonzero parity has both MOD values on each coset: a zero,
singleton, or pair of inputs supplies the witnesses. -/
theorem even_coset_nonconstant (L : Nat → Bool)
    (hev : dot 5 L KnuthCrit5.ones5 = false) (hn : ∃ i, i < 5 ∧ L i = true)
    (b c : Bool) (he : ∀ x, dot 5 L x = b → MOD 3 1 5 x = c) : False := by
  obtain ⟨i, hi, hLi⟩ := hn
  obtain ⟨j, hj, hLj⟩ : ∃ j, j < 5 ∧ L j = false := by
    apply Classical.byContradiction
    intro hn
    have ha : ∀ j, j < 5 → L j = true := by
      intro j hj
      cases hL : L j with
      | false => exact (hn ⟨j, hj, hL⟩).elim
      | true => rfl
    have hm : dot 5 L KnuthCrit5.ones5 = dot 5 KnuthCrit5.ones5 KnuthCrit5.ones5 := by
      rw [dot_comm 5 L]
      apply dot_congr
      intro j hj
      simp [ha j hj, KnuthCrit5.ones5, hj]
    rw [hm] at hev
    contradiction
  have hij : i ≠ j := by intro e; subst j; rw [hLi] at hLj; cases hLj
  have pc1 (k : Nat) (hk : k < 5) : popcountBelow 5 (upd (fun _ => false) k true) = 1 := by
    have hp := popcountBelow_upd_lt 5 k hk true (fun _ => false)
    rw [popcountBelow_false] at hp
    simpa using hp
  cases b with
  | false =>
      have h0 := he (fun _ => false) (dot_zero_arg L _ 5 (fun _ _ => rfl))
      have h1 := he (upd (fun _ => false) j true) (by rw [dot_unit 5 j L hj, hLj])
      simp [MOD, popcountBelow_false] at h0
      simp [MOD, pc1 j hj] at h1
      cases h0.symm.trans h1
  | true =>
      have h1 := he (upd (fun _ => false) i true) (by rw [dot_unit 5 i L hi, hLi])
      have h2 := he (upd (upd (fun _ => false) i true) j true) (by
        rw [dot_upd 5 j L _ true hj, dot_unit 5 i L hi, hLi, hLj]; rfl)
      have pc2 : popcountBelow 5 (upd (upd (fun _ => false) i true) j true) = 2 := by
        have hp := popcountBelow_upd_lt 5 j hj true (upd (fun _ => false) i true)
        rw [pc1 i hi] at hp
        simpa [upd, Ne.symm hij] using hp
      simp [MOD, pc1 i hi] at h1
      simp [MOD, pc2] at h2
      cases h1.symm.trans h2

end KnuthF2
