import KnuthConjecture.Small.L4InputANDXorConsumerFalseOutputBoundary

set_option autoImplicit false
namespace L4Parity
open L4R3Antichain
open L4R3CascadeLength
open L4R3TrueBlockedOutput
open L4R3TerminalOutputComplete
open L4InputANDXorConsumerFalseOutputBoundary
open L4R3OutputBypass
open L4OutputBypassCounts
open L4OutputBypassLong
open L4R3EliminationAdapter

theorem removeAt_getD_gt
    {α : Type}
    (xs : List α) (d : α)
    (p u : Nat)
    (hup : u < p) :
    (removeAt u xs).getD (p - 1) d =
      xs.getD p d := by
  induction xs generalizing p u with
  | nil =>
      simp [removeAt]
  | cons a rest ih =>
      cases u with
      | zero =>
          cases p with
          | zero =>
              omega
          | succ p =>
              simp [removeAt]
      | succ u =>
          cases p with
          | zero =>
              omega
          | succ p =>
              have hup' : u < p := by omega
              cases p with
              | zero =>
                  omega
              | succ p =>
                  simpa [removeAt] using
                    ih (Nat.succ p) u hup'

private theorem removeAt_get_gt
    {α : Type}
    (xs : List α)
    (p u : Nat)
    (hup : u < p)
    (hp : p < xs.length)
    (hp' :
      p - 1 < (removeAt u xs).length) :
    (removeAt u xs).get ⟨p - 1, hp'⟩ =
      xs.get ⟨p, hp⟩ := by
  induction xs generalizing p u with
  | nil =>
      simp at hp
  | cons a rest ih =>
      cases u with
      | zero =>
          cases p with
          | zero =>
              omega
          | succ p =>
              simp only [removeAt, Nat.succ_sub_one, List.get_cons_succ]
      | succ u =>
          cases p with
          | zero =>
              omega
          | succ p =>
              have hup' : u < p := by omega
              cases p with
              | zero =>
                  omega
              | succ p =>
                  simp only [removeAt, Nat.succ_sub_one, List.get_cons_succ]
                    at hp' ⊢
                  have hp'' :
                      p < (removeAt u rest).length := by
                    simpa using hp'
                  exact
                    ih (Nat.succ p) u hup'
                      (by simpa using hp)
                      hp''

theorem deleteGate_getD_after
    (c : Circuit)
    {u p : Nat}
    (hu : u < c.length)
    (hp : p < c.length)
    (hup : u < p) :
    (deleteGate u c).getD
        (p - 1) GATE_DEFAULT =
      shiftGate u (c.getD p GATE_DEFAULT) := by
  have hpRem :
      p - 1 < (removeAt u c).length := by
    rw [removeAt_length u c hu]
    omega

  have hpD :
      p - 1 < (deleteGate u c).length := by
    rw [deleteGate_length u c hu]
    omega

  rw [
    L4R3EliminationAdapter.getD_eq_get_of_lt
      (deleteGate u c)
      (p - 1) hpD GATE_DEFAULT]

  have hmap :
      (deleteGate u c).get ⟨p - 1, hpD⟩ =
        shiftGate u
          ((removeAt u c).get ⟨p - 1, hpRem⟩) := by
    unfold deleteGate
    simp [List.getElem_map]

  rw [hmap]
  rw [removeAt_get_gt c p u hup hp hpRem]

  rw [
    ← L4R3EliminationAdapter.getD_eq_get_of_lt
      c p hp GATE_DEFAULT]

theorem deleteGate_getD_before
    (c : Circuit)
    {u p : Nat}
    (hu : u < c.length)
    (hp : p < c.length)
    (hpu : p < u) :
    (deleteGate u c).getD p GATE_DEFAULT =
      shiftGate u (c.getD p GATE_DEFAULT) := by
  have hpRem : p < (removeAt u c).length := by
    rw [removeAt_length u c hu]
    omega
  have hpD : p < (deleteGate u c).length := by
    rw [deleteGate_length u c hu]
    omega
  rw [L4R3EliminationAdapter.getD_eq_get_of_lt
    (deleteGate u c) p hpD GATE_DEFAULT]
  have hmap :
      (deleteGate u c).get ⟨p, hpD⟩ =
        shiftGate u ((removeAt u c).get ⟨p, hpRem⟩) := by
    unfold deleteGate
    simp [List.getElem_map]
  rw [hmap, removeAt_get_lt c p u hpu hp hpRem]
  rw [← L4R3EliminationAdapter.getD_eq_get_of_lt
    c p hp GATE_DEFAULT]

theorem ReadsGateAt_deleteGate_after
    (c : Circuit)
    {u m t : Nat}
    (hu : u < c.length)
    (ht : t < c.length)
    (hum : u < m)
    (hmt : m < t)
    (hread : ReadsGateAt c t m) :
    ReadsGateAt
      (deleteGate u c)
      (t - 1) (m - 1) := by
  unfold ReadsGateAt at hread ⊢

  rw [deleteGate_getD_after c hu ht (by omega)]

  rcases hread with h | h
  · left
    change
      shiftDownWire u
          (c.getD t GATE_DEFAULT).lhs =
        Wire.gate (m - 1)
    rw [h]
    simp [shiftDownWire, show m > u by omega]
  · right
    change
      shiftDownWire u
          (c.getD t GATE_DEFAULT).rhs =
        Wire.gate (m - 1)
    rw [h]
    simp [shiftDownWire, show m > u by omega]

private theorem DegenAllX_truncBiasGate_le
    (c : Circuit)
    (k : Nat)
    (bias : Bool)
    {q : Nat}
    (hq : q ≤ k)
    (hk : k < c.length)
    (hdeg : DegenAllX c q) :
    DegenAllX (truncBiasGate c k bias) q := by
  by_cases hqk : q = k
  · subst q
    exact DegenAllX_truncBiasGate_at c k bias hk hdeg
  · have hqlt : q < k := by omega
    exact DegenAllX_truncBiasGate_of_lt c k bias q hqlt hk hdeg

theorem length5_r0_output_two_internal_impossible
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 3 x)
    (hlen : c.length = 5)
    {q p r : Nat}
    (hq : q < c.length)
    (hqOut : q + 1 = c.length)
    (hpInternal : p + 1 < c.length)
    (hrInternal : r + 1 < c.length)
    (hpr : p ≠ r)
    (hdegQ : DegenAllX c q)
    (hdegP : DegenAllX c p)
    (hdegR : DegenAllX c r) :
    False := by
  obtain ⟨k, bias, hkq, hout⟩ :=
    output_degen_r0_has_gate_source
      c hcomp hq hqOut hdegQ

  have hk : k < c.length := by omega

  let e := truncBiasGate c k bias

  have heWF : WFFrom 0 e :=
    WFFrom_truncBiasGate c hwf k bias

  have heOut :
      ∀ x,
        circuitOutput e x =
          circuitOutput c x := by
    intro x
    dsimp [e]
    rw [circuitOutput_truncBiasGate c x hk bias]
    exact (hout x).symm

  have heComp :
      ∀ x,
        circuitOutput e x =
          MOD 3 0 3 x := by
    intro x
    rw [heOut x]
    exact hcomp x

  have heLen :
      e.length = k + 1 := by
    dsimp [e]
    exact truncBiasGate_length c hk bias

  have hlow : 3 ≤ e.length :=
    L3StructuralLower.lower_r0_wf heWF heComp

  have hq4 : q = 4 := by
    rw [hlen] at hqOut
    omega

  have hkCases : k = 2 ∨ k = 3 := by
    rw [heLen] at hlow
    rw [hq4] at hkq
    omega

  rcases hkCases with hk2 | hk3
  · subst k

    have heLen3 : e.length = 3 := by
      rw [heLen]

    have hsmall :
        p ≤ 2 ∨ r ≤ 2 := by
      rw [hlen] at hpInternal hrInternal
      omega

    rcases hsmall with hp2 | hr2
    · have hdegE : DegenAllX e p := by
        dsimp [e]
        exact DegenAllX_truncBiasGate_le c 2 bias hp2 hk hdegP

      exact
        length3_r0_no_degen
          e heWF heComp heLen3
          (by rw [heLen3]; omega)
          hdegE
    · have hdegE : DegenAllX e r := by
        dsimp [e]
        exact DegenAllX_truncBiasGate_le c 2 bias hr2 hk hdegR

      exact
        length3_r0_no_degen
          e heWF heComp heLen3
          (by rw [heLen3]; omega)
          hdegE

  · subst k

    have heLen4 : e.length = 4 := by
      rw [heLen]

    by_cases hp3 : p = 3
    · subst p

      have hr3 : r < 3 := by
        rw [hlen] at hrInternal
        omega

      have hdegOut : DegenAllX e 3 := by
        dsimp [e]
        exact
          DegenAllX_truncBiasGate_at
            c 3 bias hk hdegP

      have hdegInt : DegenAllX e r := by
        dsimp [e]
        exact DegenAllX_truncBiasGate_le c 3 bias (by omega) hk hdegR

      exact
        length4_r0_output_with_internal_impossible
          e heWF heComp heLen4
          (q := 3) (s := r)
          (by rw [heLen4]; omega)
          (by rw [heLen4])
          (by rw [heLen4]; omega)
          (by omega)
          hdegOut hdegInt

    · by_cases hr3eq : r = 3
      · subst r

        have hp3lt : p < 3 := by
          rw [hlen] at hpInternal
          omega

        have hdegOut : DegenAllX e 3 := by
          dsimp [e]
          exact
            DegenAllX_truncBiasGate_at
              c 3 bias hk hdegR

        have hdegInt : DegenAllX e p := by
          dsimp [e]
          exact DegenAllX_truncBiasGate_le c 3 bias (by omega) hk hdegP

        exact
          length4_r0_output_with_internal_impossible
            e heWF heComp heLen4
            (q := 3) (s := p)
            (by rw [heLen4]; omega)
            (by rw [heLen4])
            (by rw [heLen4]; omega)
            hp3
            hdegOut hdegInt

      · have hp3lt : p < 3 := by
          rw [hlen] at hpInternal
          omega
        have hr3lt : r < 3 := by
          rw [hlen] at hrInternal
          omega

        have hdegPE : DegenAllX e p := by
          dsimp [e]
          exact DegenAllX_truncBiasGate_le c 3 bias (by omega) hk hdegP

        have hdegRE : DegenAllX e r := by
          dsimp [e]
          exact DegenAllX_truncBiasGate_le c 3 bias (by omega) hk hdegR

        obtain ⟨d, hdWF, hdOut, hdLen⟩ :=
          eliminate2_allX_length
            e heWF
            (p := p) (q := r)
            (by rw [heLen4]; omega)
            (by rw [heLen4]; omega)
            hpr
            (by rw [heLen4]; omega)
            (by rw [heLen4]; omega)
            hdegPE hdegRE

        have hdComp :
            ∀ x,
              circuitOutput d x =
                MOD 3 0 3 x := by
          intro x
          rw [hdOut x]
          exact heComp x

        exact
          lower_r0_contra_of_len_le_two_local
            hdWF hdComp
            (by omega)

theorem r0_delete_private_predecessor_wave_impossible
    (c : Circuit)
    (hwf : WFFrom 0 c)
    (hcomp :
      ∀ x : Nat → Bool,
        circuitOutput c x = MOD 3 0 3 x)
    (hlen : c.length = 6)
    {u m t : Nat}
    {bm : Bool}
    (hu0 : 0 < u)
    (hum : u < m)
    (hmt : m < t)
    (ht : t < c.length)
    (hnoref : noRefTo u c)
    (hdeg0 : DegenAllX c 0)
    (hmConst :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] c).getD
          m false = bm)
    (hreadTM : ReadsGateAt c t m) :
    False := by
  have hu : u < c.length := by omega

  have huInternal :
      u + 1 < c.length := by omega

  let d := deleteGate u c

  have hdWF : WFFrom 0 d := by
    dsimp [d]
    exact
      WFFrom_deleteGate
        u c hu hwf hnoref

  have hrun :
      ∀ x,
        runCircuitAux x [] d =
          removeAt u
            (runCircuitAux x [] c) := by
    intro x
    dsimp [d]
    exact
      deleteGate_correct
        u x c hu hnoref

  have hdLen : d.length = 5 := by
    dsimp [d]
    rw [deleteGate_length u c hu]
    rw [hlen]

  have hdOut :
      ∀ x,
        circuitOutput d x =
          circuitOutput c x := by
    intro x
    unfold circuitOutput
    rw [hrun x]
    exact
      removeAt_getLastD_eq_of_ne_last
        (runCircuitAux x [] c)
        false u
        (by
          rw [runCircuitAux_length]
          exact huInternal)

  have hdComp :
      ∀ x,
        circuitOutput d x =
          MOD 3 0 3 x := by
    intro x
    rw [hdOut x]
    exact hcomp x

  have hdeg0D :
      DegenAllX d 0 :=
    DegenAllX_transport
      c d u 0 hu0 hrun hdeg0

  have hmD :
      m - 1 < d.length := by
    rw [hdLen]
    rw [hlen] at ht
    omega

  have hmConstD :
      ∀ x,
        (runCircuitAux x [] d).getD
            (m - 1) false = bm := by
    intro x
    rw [hrun x]
    rw [
      removeAt_getD_gt
        (runCircuitAux x [] c)
        false m u hum]
    exact hmConst x

  have hdegMD :
      DegenAllX d (m - 1) :=
    Or.inl ⟨bm, hmConstD⟩

  have htD :
      t - 1 < d.length := by
    rw [hdLen]
    rw [hlen] at ht
    omega

  have hreadD :
      ReadsGateAt d (t - 1) (m - 1) := by
    dsimp [d]
    exact
      ReadsGateAt_deleteGate_after
        c hu ht hum hmt hreadTM

  have hrefD :
      (d.get ⟨t - 1, htD⟩).lhs =
          Wire.gate (m - 1) ∨
      (d.get ⟨t - 1, htD⟩).rhs =
          Wire.gate (m - 1) := by
    have h := hreadD
    unfold ReadsGateAt at h
    rw [
      L4R3EliminationAdapter.getD_eq_get_of_lt
        d (t - 1) htD GATE_DEFAULT] at h
    exact h

  have hdegTD :
      DegenAllX d (t - 1) :=
    cascade_degenAllX
      d hdWF
      (m - 1) bm hmConstD
      (t - 1) htD hrefD

  have h0D : 0 < d.length := by
    rw [hdLen]
    omega

  have h0Internal :
      0 + 1 < d.length := by
    rw [hdLen]
    omega

  have hmInternal :
      (m - 1) + 1 < d.length := by
    rw [hdLen]
    rw [hlen] at ht
    omega

  have h0m : 0 ≠ m - 1 := by omega

  have h0t : 0 ≠ t - 1 := by omega

  have hmtD :
      m - 1 ≠ t - 1 := by omega

  by_cases htInternal :
      t + 1 < c.length
  · have htDInternal :
        (t - 1) + 1 < d.length := by
      rw [hdLen]
      rw [hlen] at htInternal
      omega

    obtain ⟨e, heWF, heOut, heLen⟩ :=
      eliminate3_any_allX_length
        d hdWF
        (p := 0)
        (q := m - 1)
        (r := t - 1)
        h0D hmD htD
        h0m h0t hmtD
        h0Internal
        hmInternal
        htDInternal
        hdeg0D hdegMD hdegTD

    have heComp :
        ∀ x,
          circuitOutput e x =
            MOD 3 0 3 x := by
      intro x
      rw [heOut x]
      exact hdComp x

    exact
      lower_r0_contra_of_len_le_two_local
        heWF heComp
        (by omega)
  · have htOut :
        t + 1 = c.length := by omega

    have htDOut :
        (t - 1) + 1 = d.length := by
      rw [hdLen]
      rw [hlen] at htOut
      omega

    exact
      length5_r0_output_two_internal_impossible
        d hdWF hdComp hdLen
        (q := t - 1)
        (p := 0)
        (r := m - 1)
        htD htDOut
        h0Internal hmInternal
        h0m
        hdegTD hdeg0D hdegMD

end L4Parity
