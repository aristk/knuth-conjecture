import KnuthConjecture.Foundations.GateEliminationBasic

set_option autoImplicit false
namespace L4R4ResidualCofactorObstructions

/-- Blocking the `r` input of `P` makes the output's `k`-derivative
    identical at `j = r` and `j ≠ r`. -/
theorem blocked_r_before_output_impossible
    (P U : Bool → Bool → Bool)
    (N : Bool → Bool)
    (Q : Bool → Bool → Bool)
    (rb : Bool)
    (hblock : ∀ z : Bool, P rb z = P rb false)
    (hEven :
      Q (P rb (U rb rb)) (N false) ≠
      Q (P rb (U rb rb)) (N true))
    (hOdd :
      Q (P rb (U (!rb) rb)) (N false) =
      Q (P rb (U (!rb) rb)) (N true)) :
    False := by
  have hp :
      P rb (U rb rb) = P rb (U (!rb) rb) := by
    calc
      P rb (U rb rb) = P rb false := hblock _
      _ = P rb (U (!rb) rb) := (hblock _).symm
  have hOdd' :
      Q (P rb (U rb rb)) (N false) =
      Q (P rb (U rb rb)) (N true) := by
    calc
      Q (P rb (U rb rb)) (N false) =
          Q (P rb (U (!rb) rb)) (N false) :=
        congrArg (fun z => Q z (N false)) hp
      _ = Q (P rb (U (!rb) rb)) (N true) := hOdd
      _ = Q (P rb (U rb rb)) (N true) :=
        congrArg (fun z => Q z (N true)) hp.symm
  exact hEven hOdd'

/-- Blocking `r` after `N` removes all dependence on `k`. -/
theorem blocked_r_after_N_impossible
    (P U : Bool → Bool → Bool)
    (N : Bool → Bool)
    (Q : Bool → Bool → Bool)
    (rb : Bool)
    (hblock : ∀ z : Bool, P rb z = P rb false)
    (hEven :
      Q (U rb rb) (P rb (N false)) ≠
      Q (U rb rb) (P rb (N true))) :
    False := by
  have hp :
      P rb (N false) = P rb (N true) := by
    calc
      P rb (N false) = P rb false := hblock _
      _ = P rb (N true) := (hblock _).symm
  exact hEven (congrArg (fun z => Q (U rb rb) z) hp)

private theorem and_blocked_first
    (a b cc x y : Bool) :
    evalGate (.andLike a b cc) a x =
      evalGate (.andLike a b cc) a y := by
  cases a <;> rfl

private theorem xor_right_cancel
    (bias first x y : Bool)
    (h :
      evalGate (.xorLike bias) first x =
      evalGate (.xorLike bias) first y) :
    x = y := by
  cases bias <;> cases first <;>
    cases x <;> cases y <;>
    simp_all [evalGate]

/-- Three `MOD(3,0,3)` cofactors cannot factor through arbitrary `U(j,r)`,
    `N(k)` and one final xorLike/andLike gate. -/
theorem separated_source_cofactor_impossible
    (fn : GateFn)
    (u00 u11 u01 n0 n1 : Bool)
    (h00 : evalGate fn u00 n0 = true)
    (h00flip : evalGate fn u00 n0 ≠ evalGate fn u00 n1)
    (h11 : evalGate fn u11 n0 = false)
    (h11flip : evalGate fn u11 n0 ≠ evalGate fn u11 n1)
    (h01flat : evalGate fn u01 n0 = evalGate fn u01 n1) :
    False := by
  cases fn with
  | xorLike bias =>
      have hn : n0 = n1 :=
        xor_right_cancel bias u01 n0 n1 h01flat
      apply h00flip
      rw [hn]
  | andLike a b cc =>
      have hu00 : u00 ≠ a := by
        intro heq
        apply h00flip
        rw [heq]
        exact and_blocked_first a b cc n0 n1
      have hu11 : u11 ≠ a := by
        intro heq
        apply h11flip
        rw [heq]
        exact and_blocked_first a b cc n0 n1
      have hu : u00 = u11 := by
        cases a <;> cases u00 <;> cases u11 <;>
          simp_all
      have hcontr : (true : Bool) = false := by
        calc
          true = evalGate (.andLike a b cc) u00 n0 := h00.symm
          _ = evalGate (.andLike a b cc) u11 n0 := by rw [hu]
          _ = false := h11
      cases hcontr

end L4R4ResidualCofactorObstructions
