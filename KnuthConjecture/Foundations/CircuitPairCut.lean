import KnuthConjecture.Foundations.GateEliminationClassify

theorem values_agree_of_pair_cut (c : Circuit) (hwf : WF c) (p i j : Nat)
    (x y : Nat → Bool)
    (hoff : ∀ m, m ≠ i → m ≠ j → x m = y m)
    (hother : ∀ q (hq : q < c.length), q ≠ p →
      refsInpB (c.get ⟨q, hq⟩) i = false ∧ refsInpB (c.get ⟨q, hq⟩) j = false)
    (hp : (runCircuitAux x [] c).getD p false = (runCircuitAux y [] c).getD p false) :
    ∀ q, (runCircuitAux x [] c).getD q false = (runCircuitAux y [] c).getD q false := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
    by_cases hq : q < c.length
    · by_cases hqp : q = p
      · subst hqp; exact hp
      · obtain ⟨hi, hj⟩ := hother q hq hqp
        obtain ⟨hlok, hrok⟩ := WFFrom_get 0 c hwf q hq
        simp only [Nat.zero_add] at hlok hrok
        have hwire : ∀ w : Wire, (w = (c.get ⟨q, hq⟩).lhs ∨ w = (c.get ⟨q, hq⟩).rhs) →
            wireRefOk q w →
            getWire x (runCircuitAux x [] c) w = getWire y (runCircuitAux y [] c) w := by
          intro w hw hok
          cases w with
          | inp m =>
              have hmi : m ≠ i := by
                intro hm; subst hm
                rcases hw with h | h
                · rw [refsInpB, ← h] at hi; simp at hi
                · rw [refsInpB, ← h] at hi; simp at hi
              have hmj : m ≠ j := by
                intro hm; subst hm
                rcases hw with h | h
                · rw [refsInpB, ← h] at hj; simp at hj
                · rw [refsInpB, ← h] at hj; simp at hj
              show x m = y m
              exact hoff m hmi hmj
          | gate t =>
              have htq : t < q := hok
              show (runCircuitAux x [] c).getD t false = (runCircuitAux y [] c).getD t false
              exact ih t htq
          | const b => rfl
        rw [runCircuitAux_getD_eq_evalGate c hwf x q hq,
          runCircuitAux_getD_eq_evalGate c hwf y q hq,
          hwire _ (Or.inl rfl) hlok, hwire _ (Or.inr rfl) hrok]
    · have hlen : (runCircuitAux x [] c).length = c.length := runCircuitAux_length x [] c
      have hlen' : (runCircuitAux y [] c).length = c.length := runCircuitAux_length y [] c
      rw [show (runCircuitAux x [] c).getD q false = false from by
            simp [List.getD, List.getElem?_eq_none (show (runCircuitAux x [] c).length ≤ q by omega)],
        show (runCircuitAux y [] c).getD q false = false from by
            simp [List.getD, List.getElem?_eq_none (show (runCircuitAux y [] c).length ≤ q by omega)]]

theorem output_agree_of_pair_cut (c : Circuit) (hwf : WF c) (p i j : Nat)
    (x y : Nat → Bool)
    (hoff : ∀ m, m ≠ i → m ≠ j → x m = y m)
    (hother : ∀ q (hq : q < c.length), q ≠ p →
      refsInpB (c.get ⟨q, hq⟩) i = false ∧ refsInpB (c.get ⟨q, hq⟩) j = false)
    (hp : (runCircuitAux x [] c).getD p false = (runCircuitAux y [] c).getD p false) :
    circuitOutput c x = circuitOutput c y := by
  have hall := values_agree_of_pair_cut c hwf p i j x y hoff hother hp
  unfold circuitOutput
  have hlx : (runCircuitAux x [] c).length = c.length := runCircuitAux_length x [] c
  have hly : (runCircuitAux y [] c).length = c.length := runCircuitAux_length y [] c
  by_cases hz : c.length = 0
  · have e1 : runCircuitAux x [] c = [] := List.eq_nil_of_length_eq_zero (by omega)
    have e2 : runCircuitAux y [] c = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [e1, e2]
  · have hnex : runCircuitAux x [] c ≠ [] := by
      intro heq; rw [heq] at hlx; simp at hlx; omega
    have hney : runCircuitAux y [] c ≠ [] := by
      intro heq; rw [heq] at hly; simp at hly; omega
    rw [getLastD_eq_getD_last _ _ hnex, getLastD_eq_getD_last _ _ hney, hlx, hly]
    exact hall (c.length - 1)

def asg3 (i j k : Nat) (a b cc : Bool) : Nat → Bool :=
  fun m => if m = i then a else if m = j then b else if m = k then cc else false

theorem asg3_off (i j k : Nat) (a b cc : Bool) (m : Nat) (hi : m ≠ i) (hj : m ≠ j) :
    asg3 i j k a b cc m = (if m = k then cc else false) := by
  simp [asg3, hi, hj]

theorem asg3_agree (i j k : Nat) (a b a' b' cc : Bool) :
    ∀ m, m ≠ i → m ≠ j → asg3 i j k a b cc m = asg3 i j k a' b' cc m := by
  intro m hi hj
  rw [asg3_off i j k a b cc m hi hj, asg3_off i j k a' b' cc m hi hj]

theorem asg3_at_i (i j k : Nat) (a b cc : Bool) : asg3 i j k a b cc i = a := by
  simp [asg3]

theorem asg3_at_j (i j k : Nat) (a b cc : Bool) (hij : j ≠ i) :
    asg3 i j k a b cc j = b := by
  simp [asg3, hij]

theorem gate0_val_indep_of_third (c : Circuit) (hwf : WF c) (h0 : 0 < c.length)
    (i j : Nat) (hji : j ≠ i)
    (hl : (c.get ⟨0, h0⟩).lhs = Wire.inp i ∨ (c.get ⟨0, h0⟩).lhs = Wire.inp j)
    (hr : (c.get ⟨0, h0⟩).rhs = Wire.inp i ∨ (c.get ⟨0, h0⟩).rhs = Wire.inp j)
    (k : Nat) (a b cc cc' : Bool) :
    (runCircuitAux (asg3 i j k a b cc) [] c).getD 0 false
      = (runCircuitAux (asg3 i j k a b cc') [] c).getD 0 false := by
  have hw : ∀ (w : Wire) (px py : List Bool),
      (w = Wire.inp i ∨ w = Wire.inp j) →
      getWire (asg3 i j k a b cc) px w = getWire (asg3 i j k a b cc') py w := by
    intro w px py hw
    rcases hw with h | h <;> subst h <;>
      show asg3 i j k a b cc _ = asg3 i j k a b cc' _
    · rw [asg3_at_i, asg3_at_i]
    · rw [asg3_at_j _ _ _ _ _ _ hji, asg3_at_j _ _ _ _ _ _ hji]
  rw [runCircuitAux_getD_eq_evalGate c hwf _ 0 h0,
    runCircuitAux_getD_eq_evalGate c hwf _ 0 h0,
    hw _ _ _ hl, hw _ _ _ hr]

/-- **R1's contradiction.**  Gate `0` reads only the pair `(i,j)`, and no
    later gate touches it either -- so the whole output factors through
    gate `0`'s single bit.  Three assignments to `(i,j)` whose cofactors
    are pairwise separated (each `hsep*` names a coordinate `cc` where
    two of them already disagree) then cannot all be realised: two of the
    three share gate `0`'s value, and `output_agree_of_pair_cut` forces
    their cofactors equal. -/
theorem pair_cut_three_cofactors_false
    (c : Circuit) (hwf : WF c) (h0 : 0 < c.length) (f : (Nat → Bool) → Bool)
    (hcomp : ∀ x, circuitOutput c x = f x)
    (i j k : Nat) (hji : j ≠ i)
    (hl : (c.get ⟨0, h0⟩).lhs = Wire.inp i ∨ (c.get ⟨0, h0⟩).lhs = Wire.inp j)
    (hr : (c.get ⟨0, h0⟩).rhs = Wire.inp i ∨ (c.get ⟨0, h0⟩).rhs = Wire.inp j)
    (hother : ∀ q (hq : q < c.length), q ≠ 0 →
      refsInpB (c.get ⟨q, hq⟩) i = false ∧ refsInpB (c.get ⟨q, hq⟩) j = false)
    (a1 b1 a2 b2 a3 b3 : Bool)
    (hsep12 : ∃ cc, f (asg3 i j k a1 b1 cc) ≠ f (asg3 i j k a2 b2 cc))
    (hsep13 : ∃ cc, f (asg3 i j k a1 b1 cc) ≠ f (asg3 i j k a3 b3 cc))
    (hsep23 : ∃ cc, f (asg3 i j k a2 b2 cc) ≠ f (asg3 i j k a3 b3 cc)) :
    False := by
  -- if two assignments share gate 0's value, their cofactors coincide
  have key : ∀ (a b a' b' : Bool),
      (runCircuitAux (asg3 i j k a b false) [] c).getD 0 false
        = (runCircuitAux (asg3 i j k a' b' false) [] c).getD 0 false →
      ∀ cc, f (asg3 i j k a b cc) = f (asg3 i j k a' b' cc) := by
    intro a b a' b' hval cc
    rw [← hcomp, ← hcomp]
    refine output_agree_of_pair_cut c hwf 0 i j _ _ (asg3_agree i j k a b a' b' cc) hother ?_
    rw [gate0_val_indep_of_third c hwf h0 i j hji hl hr k a b cc false,
      gate0_val_indep_of_third c hwf h0 i j hji hl hr k a' b' cc false]
    exact hval
  -- three Booleans, two must agree
  rcases hsep12 with ⟨c12, h12⟩
  rcases hsep13 with ⟨c13, h13⟩
  rcases hsep23 with ⟨c23, h23⟩
  cases hb1 : (runCircuitAux (asg3 i j k a1 b1 false) [] c).getD 0 false <;>
    cases hb2 : (runCircuitAux (asg3 i j k a2 b2 false) [] c).getD 0 false <;>
      cases hb3 : (runCircuitAux (asg3 i j k a3 b3 false) [] c).getD 0 false
  · exact h12 (key a1 b1 a2 b2 (by rw [hb1, hb2]) c12)
  · exact h12 (key a1 b1 a2 b2 (by rw [hb1, hb2]) c12)
  · exact h13 (key a1 b1 a3 b3 (by rw [hb1, hb3]) c13)
  · exact h23 (key a2 b2 a3 b3 (by rw [hb2, hb3]) c23)
  · exact h23 (key a2 b2 a3 b3 (by rw [hb2, hb3]) c23)
  · exact h13 (key a1 b1 a3 b3 (by rw [hb1, hb3]) c13)
  · exact h12 (key a1 b1 a2 b2 (by rw [hb1, hb2]) c12)
  · exact h12 (key a1 b1 a2 b2 (by rw [hb1, hb2]) c12)
