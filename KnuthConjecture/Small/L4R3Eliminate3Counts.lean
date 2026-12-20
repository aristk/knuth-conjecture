import KnuthConjecture.Small.L4R3CascadeLength

set_option autoImplicit false
namespace L4R3Eliminate3Counts
open L4R3CascadeLength

/--
A strengthened sorted three-gate elimination theorem.

Unlike the two existing wrappers, this theorem keeps the `mu` equation and
the exact length equation for the same output circuit.  This is the form
needed for exact `Acount`/`Xcount` bookkeeping.
-/
theorem eliminate3_sorted_mu_length
    (c : Circuit) (hwf : WFFrom 0 c)
    (p1 p2 p3 : Nat)
    (h1 : p1 < c.length)
    (h2 : p2 < c.length)
    (h3 : p3 < c.length)
    (h12 : p2 < p1)
    (h23 : p3 < p2)
    (hlast : p1 + 1 < c.length)
    (d1 : DegenAllX c p1)
    (d2 : DegenAllX c p2)
    (d3 : DegenAllX c p3) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x = circuitOutput c x) ∧
      d.length + 3 = c.length ∧
      mu d +
          weight (c.get ⟨p1, h1⟩).fn +
          weight (c.get ⟨p2, h2⟩).fn +
          weight (c.get ⟨p3, h3⟩).fn =
        mu c := by
  obtain
    ⟨c1, hwf1, hmu1, hrun1,
      hlen1, hcontent1⟩ :=
    eliminate_step_allX c hwf p1 h1 d1
  have h2' : p2 < c1.length := by omega
  have h3' : p3 < c1.length := by omega
  have hlast2 : p2 + 1 < c1.length := by omega
  have d2' : DegenAllX c1 p2 :=
    DegenAllX_transport
      c c1 p1 p2 h12 hrun1 d2
  have d3' : DegenAllX c1 p3 :=
    DegenAllX_transport
      c c1 p1 p3 (by omega) hrun1 d3

  obtain
    ⟨c2, hwf2, hmu2, hrun2,
      hlen2, hcontent2⟩ :=
    eliminate_step_allX c1 hwf1 p2 h2' d2'
  have h3'' : p3 < c2.length := by omega
  have d3'' : DegenAllX c2 p3 :=
    DegenAllX_transport
      c1 c2 p2 p3 h23 hrun2 d3'

  obtain
    ⟨c3, hwf3, hmu3, hrun3,
      hlen3, _hcontent3⟩ :=
    eliminate_step_allX c2 hwf2 p3 h3'' d3''

  have hcontent2' :
      c1.get ⟨p2, h2'⟩ =
        c.get ⟨p2, h2⟩ :=
    hcontent1 p2 h12 h2 h2'
  have hcontent3_1 :
      c1.get ⟨p3, h3'⟩ =
        c.get ⟨p3, h3⟩ :=
    hcontent1 p3 (by omega) h3 h3'
  have hcontent3_2 :
      c2.get ⟨p3, h3''⟩ =
        c1.get ⟨p3, h3'⟩ :=
    hcontent2 p3 h23 h3' h3''

  refine ⟨c3, hwf3, ?_, by omega, ?_⟩
  · intro x
    have hlenx :
        (runCircuitAux x [] c).length = c.length :=
      runCircuitAux_length x [] c
    have hrem1 :
        (removeAt p1
          (runCircuitAux x [] c)).length =
          c.length - 1 := by
      rw [removeAt_length p1 _
        (by rwa [hlenx])]
      rw [hlenx]
    have hrem2 :
        (removeAt p2
          (removeAt p1
            (runCircuitAux x [] c))).length =
          c.length - 2 := by
      rw [removeAt_length p2 _ (by omega)]
      rw [hrem1]
      omega
    unfold circuitOutput
    rw [hrun3 x, hrun2 x, hrun1 x]
    rw [removeAt_getLastD_eq_of_ne_last
          (removeAt p2
            (removeAt p1
              (runCircuitAux x [] c)))
          false p3]
    · rw [removeAt_getLastD_eq_of_ne_last
            (removeAt p1
              (runCircuitAux x [] c))
            false p2]
      · exact
          removeAt_getLastD_eq_of_ne_last
            (runCircuitAux x [] c)
            false p1
            (by
              rw [hlenx]
              exact hlast)
      · rw [hrem1]
        omega
    · rw [hrem2]
      omega
  · have e2 :
        weight (c1.get ⟨p2, h2'⟩).fn =
          weight (c.get ⟨p2, h2⟩).fn := by
      rw [hcontent2']
    have e3 :
        weight (c2.get ⟨p3, h3''⟩).fn =
          weight (c.get ⟨p3, h3⟩).fn := by
      rw [hcontent3_2, hcontent3_1]
    omega

/--
Order-independent three-position wrapper carrying both exact length and
exact weighted-measure change for the same witness.
-/
theorem eliminate3_allX_mu_length
    (c : Circuit) (hwf : WFFrom 0 c)
    (posQ posP posR : Nat)
    (hqr : posQ < posR)
    (hposQ : posQ < c.length)
    (hposP : posP < c.length)
    (hposR : posR < c.length)
    (hneQP : posQ ≠ posP)
    (hnePR : posP ≠ posR)
    (_hlastQ : posQ + 1 < c.length)
    (hlastP : posP + 1 < c.length)
    (hlastR : posR + 1 < c.length)
    (hdegQ : DegenAllX c posQ)
    (hdegP : DegenAllX c posP)
    (hdegR : DegenAllX c posR) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x = circuitOutput c x) ∧
      d.length + 3 = c.length ∧
      mu d +
          weight (c.get ⟨posQ, hposQ⟩).fn +
          weight (c.get ⟨posP, hposP⟩).fn +
          weight (c.get ⟨posR, hposR⟩).fn =
        mu c := by
  rcases Nat.lt_or_ge posP posQ with hPQ | hPQge
  · obtain ⟨d, hdWF, hdOut, hdLen, hdMu⟩ :=
      eliminate3_sorted_mu_length
        c hwf
        posR posQ posP
        hposR hposQ hposP
        hqr hPQ hlastR
        hdegR hdegQ hdegP
    refine ⟨d, hdWF, hdOut, hdLen, ?_⟩
    omega
  · rcases Nat.lt_or_ge posP posR with hPR | hPRge
    · have hQP : posQ < posP := by omega
      obtain ⟨d, hdWF, hdOut, hdLen, hdMu⟩ :=
        eliminate3_sorted_mu_length
          c hwf
          posR posP posQ
          hposR hposP hposQ
          hPR hQP hlastR
          hdegR hdegP hdegQ
      refine ⟨d, hdWF, hdOut, hdLen, ?_⟩
      omega
    · have hRP : posR < posP := by omega
      obtain ⟨d, hdWF, hdOut, hdLen, hdMu⟩ :=
        eliminate3_sorted_mu_length
          c hwf
          posP posR posQ
          hposP hposR hposQ
          hRP hqr hlastP
          hdegP hdegR hdegQ
      refine ⟨d, hdWF, hdOut, hdLen, ?_⟩
      omega

/--
If the three eliminated positions consist of one `andLike` gate followed by
two `xorLike` gates in the `eliminate3_allX` interface, then the resulting
circuit has exactly one fewer AND and exactly two fewer XOR gates.
-/
theorem eliminate3_allX_oneAnd_twoXor_counts
    (c : Circuit) (hwf : WFFrom 0 c)
    (posQ posP posR : Nat)
    (hqr : posQ < posR)
    (hposQ : posQ < c.length)
    (hposP : posP < c.length)
    (hposR : posR < c.length)
    (hneQP : posQ ≠ posP)
    (hnePR : posP ≠ posR)
    (hlastQ : posQ + 1 < c.length)
    (hlastP : posP + 1 < c.length)
    (hlastR : posR + 1 < c.length)
    (hdegQ : DegenAllX c posQ)
    (hdegP : DegenAllX c posP)
    (hdegR : DegenAllX c posR)
    (a b cc xp xr : Bool)
    (hfnQ :
      (c.get ⟨posQ, hposQ⟩).fn =
        GateFn.andLike a b cc)
    (hfnP :
      (c.get ⟨posP, hposP⟩).fn =
        GateFn.xorLike xp)
    (hfnR :
      (c.get ⟨posR, hposR⟩).fn =
        GateFn.xorLike xr) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x = circuitOutput c x) ∧
      d.length + 3 = c.length ∧
      Acount c = Acount d + 1 ∧
      Xcount c = Xcount d + 2 := by
  obtain ⟨d, hdWF, hdOut, hdLen, hdMu⟩ :=
    eliminate3_allX_mu_length
      c hwf
      posQ posP posR
      hqr hposQ hposP hposR
      hneQP hnePR
      hlastQ hlastP hlastR
      hdegQ hdegP hdegR

  have hwQ :
      weight (c.get ⟨posQ, hposQ⟩).fn = 2 := by
    rw [hfnQ]
    rfl
  have hwP :
      weight (c.get ⟨posP, hposP⟩).fn = 3 := by
    rw [hfnP]
    rfl
  have hwR :
      weight (c.get ⟨posR, hposR⟩).fn = 3 := by
    rw [hfnR]
    rfl

  have hpartsC :
      Xcount c + Acount c = c.length :=
    Xcount_Acount_length c
  have hpartsD :
      Xcount d + Acount d = d.length :=
    Xcount_Acount_length d
  have hweightedC :
      mu c = 3 * Xcount c + 2 * Acount c :=
    mu_eq_weighted c
  have hweightedD :
      mu d = 3 * Xcount d + 2 * Acount d :=
    mu_eq_weighted d

  refine ⟨d, hdWF, hdOut, hdLen, ?_, ?_⟩
  · omega
  · omega

end L4R3Eliminate3Counts
