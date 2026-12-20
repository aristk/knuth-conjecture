import KnuthConjecture.Foundations.GateEliminationBasic

set_option autoImplicit false
namespace L4R4BranchCofactorCore

/-- Shape A after fixing the mixed input: U = j XOR r XOR s,
    P = AND(r,U), N = AND(k,P), output = H(N).
    All input hypotheses are the indicated *cofactor* equalities; they
    must be established from the actual circuit and its MOD semantics. -/
theorem shapeA_cofactor_contradiction
    (P : Bool → Bool → Bool)
    (N : Bool → Bool → Bool)
    (H : Bool → Bool)
    (s enable : Bool)
    (hcolumn : ∀ u : Bool,
      P false u = P true u →
      P false (!u) ≠ P true (!u))
    (hblock : ∀ p : Bool,
      p ≠ enable → N false p = N true p)
    (h00 : H (N false (P false s)) ≠
      H (N true (P false s)))
    (h11 : H (N false (P true s)) ≠
      H (N true (P true s)))
    (h01 : H (N false (P true (!s))) =
      H (N true (P true (!s))))
    (h10 : H (N false (P false (!s))) =
      H (N true (P false (!s)))) :
    False := by
  have hp0 : P false s = enable := by
    by_cases heq : P false s = enable
    · exact heq
    · exact False.elim
        (h00 (congrArg H (hblock (P false s) heq)))
  have hp1 : P true s = enable := by
    by_cases heq : P true s = enable
    · exact heq
    · exact False.elim
        (h11 (congrArg H (hblock (P true s) heq)))
  have hsensitive : H (N false enable) ≠ H (N true enable) := by
    simpa only [hp0] using h00
  have hodd0 : P false (!s) ≠ enable := by
    intro heq
    have hflat : H (N false enable) = H (N true enable) := by
      simpa only [heq] using h10
    exact hsensitive hflat
  have hodd1 : P true (!s) ≠ enable := by
    intro heq
    have hflat : H (N false enable) = H (N true enable) := by
      simpa only [heq] using h01
    exact hsensitive hflat
  have hoddEq : P false (!s) = P true (!s) := by
    cases he : enable <;>
      cases h0 : P false (!s) <;>
      cases h1 : P true (!s) <;>
      simp_all
  exact (hcolumn s (hp0.trans hp1.symm)) hoddEq

def bitVal (b : Bool) : Nat :=
  if b then 1 else 0

def mod40Reduced (j k r : Bool) : Bool :=
  decide ((bitVal j + bitVal k + bitVal r) % 3 = 0)

/-- Shape A is impossible when its two intermediate signals are actual
    `andLike` gates and its output agrees with the MOD(3,0,4) cofactor. -/
theorem shapeA_mod40_impossible
    (s : Bool)
    (P N : Bool → Bool → Bool)
    (H : Bool → Bool)
    (hP : ∃ a b cc : Bool,
      ∀ r u : Bool,
        P r u = evalGate (.andLike a b cc) r u)
    (hN : ∃ a b cc : Bool,
      ∀ k p : Bool,
        N k p = evalGate (.andLike a b cc) k p)
    (hcomp : ∀ j k r : Bool,
      H (N k (P r (xor (xor j r) s))) =
        mod40Reduced j k r) :
    False := by
  rcases hP with ⟨aP, bP, cP, hP⟩
  rcases hN with ⟨aN, bN, cN, hN⟩

  have hcolumn :
      ∀ u : Bool,
        P false u = P true u →
        P false (!u) ≠ P true (!u) := by
    intro u hEq
    have hEq' :
        evalGate (.andLike aP bP cP) false u =
          evalGate (.andLike aP bP cP) true u := by
      simpa only [hP false u, hP true u] using hEq
    simp only [hP false (!u), hP true (!u)]
    cases aP <;>
      cases bP <;>
      cases cP <;>
      cases u <;>
      simp [evalGate] at hEq' ⊢

  have hblock :
      ∀ p : Bool,
        p ≠ !bN →
        N false p = N true p := by
    intro p hp
    simp only [hN false p, hN true p]
    cases aN <;>
      cases bN <;>
      cases cN <;>
      cases p <;>
      simp [evalGate] at hp ⊢

  have h00F :
      H (N false (P false s)) = true := by
    simpa [mod40Reduced, bitVal] using
      (hcomp false false false)

  have h00T :
      H (N true (P false s)) = false := by
    simpa [mod40Reduced, bitVal] using
      (hcomp false true false)

  have h00 :
      H (N false (P false s)) ≠
        H (N true (P false s)) := by
    intro hEq
    have hbad : (true : Bool) = false := by
      calc
        true = H (N false (P false s)) := h00F.symm
        _ = H (N true (P false s)) := hEq
        _ = false := h00T
    cases hbad

  have h11F :
      H (N false (P true s)) = false := by
    simpa [mod40Reduced, bitVal] using
      (hcomp true false true)

  have h11T :
      H (N true (P true s)) = true := by
    simpa [mod40Reduced, bitVal] using
      (hcomp true true true)

  have h11 :
      H (N false (P true s)) ≠
        H (N true (P true s)) := by
    intro hEq
    have hbad : (false : Bool) = true := by
      calc
        false = H (N false (P true s)) := h11F.symm
        _ = H (N true (P true s)) := hEq
        _ = true := h11T
    cases hbad

  have h01F :
      H (N false (P true (!s))) = false := by
    simpa [mod40Reduced, bitVal] using
      (hcomp false false true)

  have h01T :
      H (N true (P true (!s))) = false := by
    simpa [mod40Reduced, bitVal] using
      (hcomp false true true)

  have h01 :
      H (N false (P true (!s))) =
        H (N true (P true (!s))) := by
    calc
      H (N false (P true (!s))) = false := h01F
      _ = H (N true (P true (!s))) := h01T.symm

  have h10F :
      H (N false (P false (!s))) = false := by
    simpa [mod40Reduced, bitVal] using
      (hcomp true false false)

  have h10T :
      H (N true (P false (!s))) = false := by
    simpa [mod40Reduced, bitVal] using
      (hcomp true true false)

  have h10 :
      H (N false (P false (!s))) =
        H (N true (P false (!s))) := by
    calc
      H (N false (P false (!s))) = false := h10F
      _ = H (N true (P false (!s))) := h10T.symm

  exact
    shapeA_cofactor_contradiction
      P N H s (!bN) hcolumn hblock h00 h11 h01 h10

/-- Shape B: after fixing i=false, P depends only on r,
    U(0,0) = U(1,1) = s, N = AND(k,P), output = Q(U,N).
    Two k-sensitive cofactors force P(0)=P(1); the k=0
    output values at (j,r)=00 and 11 are then forced equal. -/
theorem shapeB_cofactor_contradiction
    (P : Bool → Bool)
    (N : Bool → Bool → Bool)
    (Q : Bool → Bool → Bool)
    (s enable : Bool)
    (hblock : ∀ p : Bool,
      p ≠ enable → N false p = N true p)
    (h00flip : Q s (N false (P false)) ≠
      Q s (N true (P false)))
    (h11flip : Q s (N false (P true)) ≠
      Q s (N true (P true)))
    (h00 : Q s (N false (P false)) = true)
    (h11 : Q s (N false (P true)) = false) :
    False := by
  have hp0 : P false = enable := by
    by_cases heq : P false = enable
    · exact heq
    · exact False.elim
        (h00flip (congrArg (Q s) (hblock (P false) heq)))
  have hp1 : P true = enable := by
    by_cases heq : P true = enable
    · exact heq
    · exact False.elim
        (h11flip (congrArg (Q s) (hblock (P true) heq)))
  have hsame :
      Q s (N false (P false)) =
      Q s (N false (P true)) := by
    rw [hp0, hp1]
  have hcontr : (true : Bool) = false :=
    h00.symm.trans (hsame.trans h11)
  cases hcontr

end L4R4BranchCofactorCore
