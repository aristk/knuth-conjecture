import KnuthConjecture.Foundations.GateEliminationMOD3Degree
import KnuthConjecture.BooleanFunctions
import KnuthConjecture.Small.KnuthCofactorParity
import KnuthConjecture.Foundations.MOD3AcountBound

/-!
# Algebraic degree

An ANF witness is an XOR of products of at most d input bits. For n ≥ 2
the least such d is exactly n or n − 1. The latter case is precisely
the residue for which the conjecture saves one gate.
-/

set_option autoImplicit false

namespace KnuthConjecture

/-- Split off the last variable. Its coefficient is the XOR of the two
    restrictions and has the same top coefficient as the original function. -/
theorem anf_bound (f : (Nat → Bool) → Bool) (n : Nat)
    (h : ∀ x y, (∀ i, i < n → x i = y i) → f x = f y) :
    HasDegLE f n ∧ (topCoeff f n = false → HasDegLE f (n - 1)) := by
  induction n generalizing f with
  | zero =>
    have e : f = (fun _ => f (fun _ => false)) :=
      funext fun x => h x _ (fun i hi => by omega)
    have hd : HasDegLE f 0 := e.symm ▸ hasDegLE_const (f (fun _ => false))
    exact ⟨hd, fun _ => hd⟩
  | succ n ih =>
    let g (b : Bool) (x : Nat → Bool) := f (updAt x n b)
    let d (x : Nat → Bool) := xor (g true x) (g false x)
    have hg (b : Bool) (x y : Nat → Bool) (e : ∀ i, i < n → x i = y i) : g b x = g b y := by
      apply h
      intro i hi
      by_cases he : i = n
      · simp [updAt, he]
      · simp [updAt, he, e i (by omega)]
    have hd (x y : Nat → Bool) (e : ∀ i, i < n → x i = y i) : d x = d y := by
      simp only [d, hg true x y e, hg false x y e]
    have split : f = fun x => xor (x n && d x) (g false x) := by
      funext x
      have ex : f x = g (x n) x := by
        apply congrArg f
        funext i
        by_cases hi : i = n <;> simp [updAt, hi]
      cases he : x n <;> rw [he] at ex <;> simp [d, ex]
    have top : topCoeff d n = topCoeff f (n + 1) := topCoeff_xor (g true) (g false) n
    have hg0 := (ih _ (hg false)).1
    obtain ⟨hd0, hd1⟩ := ih _ hd
    have combine (k : Nat) (hk : HasDegLE d k) : HasDegLE f (max (1 + k) n) := by
      rw [split]
      exact hasDegLE_xor (hasDegLE_and (hasDegLE_inp n) hk) hg0
    refine ⟨hasDegLE_mono (combine n hd0) (by omega), ?_⟩
    intro ht
    have ht' := top.trans ht
    by_cases hn : n = 0
    · have hz (x) : d x = false := by
        rw [hd x (fun _ => false) (fun i hi => by omega)]
        rw [hn] at ht'
        exact ht'
      rw [split]
      simp only [hz, Bool.and_false, Bool.false_xor, Nat.add_sub_cancel]
      exact hg0
    exact hasDegLE_mono (combine _ (hd1 ht')) (by omega)

#print axioms anf_bound

/-- The expected degree in the two residue classes. -/
def mod3Degree (n r : Nat) : Nat := n - (if (n + r) % 3 = 0 then 1 else 0)

theorem top_coefficient {n : Nat} (hn : 0 < n) (r : Nat) :
    topCoeff (MOD 3 r n) n = decide ((n + r) % 3 ≠ 0) :=
  KnuthCofactorParity.TR_residue n hn r

#print axioms top_coefficient

theorem degree_iff {n : Nat} (hn : 2 ≤ n) (r d : Nat) :
    HasDegLE (MOD 3 r n) d ↔ mod3Degree n r ≤ d := by
  obtain ⟨hu, hz⟩ := anf_bound (MOD 3 r n) n (by
    intro x y he
    rw [← mod3_first, ← mod3_first]
    exact congrArg (mod3 n r) (funext fun i => he i i.isLt))
  have ht := top_coefficient (n := n) (by omega) r
  unfold mod3Degree
  split
  · rename_i h
    have low : ¬ HasDegLE (MOD 3 r n) (n - 2) := by
      have e : MOD 3 r n = MOD 3 (r % 3) n := by
        funext x
        simp [MOD]
      rw [e]
      exact not_hasDegLE_MOD3 _ _ (by omega) hn
    refine ⟨fun hle => ?_, fun hle => hasDegLE_mono (hz (by simpa [h] using ht)) hle⟩
    apply Classical.byContradiction
    intro hd
    exact low (hasDegLE_mono hle (by omega))
  · rename_i h
    have low := not_hasDegLE_MOD3_full r n (by omega)
      (by simpa [TR, h] using ht)
    refine ⟨fun hle => ?_, fun hle => hasDegLE_mono hu (by omega)⟩
    apply Classical.byContradiction
    intro hd
    exact low (hasDegLE_mono hle (by omega))

#print axioms degree_iff

/-- The degree characterization in terms of the public, finite-input function. -/
theorem degree_finite {n : Nat} (hn : 2 ≤ n) (r d : Nat) :
    HasDegLE (fun x => mod3 n r (first n x)) d ↔ mod3Degree n r ≤ d := by
  simpa only [mod3_first] using degree_iff hn r d

#print axioms degree_finite

/-- The normalized XOR/AND representation needs at least degree minus one AND gates. -/
theorem nonlinear_count {n r : Nat} (hn : 2 ≤ n) {c : Circuit} (hw : WFFrom 0 c)
    (hc : ∀ x, circuitOutput c x = MOD 3 r n x) : mod3Degree n r ≤ Acount c + 1 := by
  apply (degree_iff hn r _).mp
  exact hasDegLE_of_eq (circuitOutput_degLE _ c rfl hw) (fun x => (hc x).symm)

#print axioms nonlinear_count

end KnuthConjecture
