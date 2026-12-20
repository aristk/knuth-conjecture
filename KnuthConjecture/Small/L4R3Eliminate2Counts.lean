import KnuthConjecture.Small.L4R3CascadeLength

set_option autoImplicit false
namespace L4R3Eliminate2Counts
open L4R3CascadeLength

/--
Two sorted internal all-x eliminations, with exact length and `mu`
bookkeeping for the same resulting circuit.
-/
theorem eliminate2_sorted_mu_length
    (c : Circuit) (hwf : WFFrom 0 c)
    (p1 p2 : Nat)
    (h1 : p1 < c.length)
    (h2 : p2 < c.length)
    (h21 : p2 < p1)
    (hlast : p1 + 1 < c.length)
    (d1 : DegenAllX c p1)
    (d2 : DegenAllX c p2) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x = circuitOutput c x) ∧
      d.length + 2 = c.length ∧
      mu d +
          weight (c.get ⟨p1, h1⟩).fn +
          weight (c.get ⟨p2, h2⟩).fn =
        mu c := by
  obtain
    ⟨c1, hwf1, hmu1, hrun1,
      hlen1, hcontent1⟩ :=
    eliminate_step_allX c hwf p1 h1 d1

  have h2' : p2 < c1.length := by omega
  have d2' : DegenAllX c1 p2 :=
    DegenAllX_transport
      c c1 p1 p2 h21 hrun1 d2

  obtain
    ⟨c2, hwf2, hmu2, hrun2,
      hlen2, _hcontent2⟩ :=
    eliminate_step_allX c1 hwf1 p2 h2' d2'

  have hcontent2 :
      c1.get ⟨p2, h2'⟩ =
        c.get ⟨p2, h2⟩ :=
    hcontent1 p2 h21 h2 h2'

  refine ⟨c2, hwf2, ?_, by omega, ?_⟩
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

    unfold circuitOutput
    rw [hrun2 x, hrun1 x]
    rw [removeAt_getLastD_eq_of_ne_last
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

  · have e2 :
        weight (c1.get ⟨p2, h2'⟩).fn =
          weight (c.get ⟨p2, h2⟩).fn := by
      rw [hcontent2]
    omega

/--
Order-independent wrapper for two distinct internal degenerate positions.
It keeps exact length and weighted-measure changes for one witness.
-/
theorem eliminate2_allX_mu_length
    (c : Circuit) (hwf : WFFrom 0 c)
    (p q : Nat)
    (hp : p < c.length)
    (hq : q < c.length)
    (hne : p ≠ q)
    (hlastP : p + 1 < c.length)
    (hlastQ : q + 1 < c.length)
    (dp : DegenAllX c p)
    (dq : DegenAllX c q) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x = circuitOutput c x) ∧
      d.length + 2 = c.length ∧
      mu d +
          weight (c.get ⟨p, hp⟩).fn +
          weight (c.get ⟨q, hq⟩).fn =
        mu c := by
  rcases Nat.lt_or_ge p q with hpq | hpq
  · obtain ⟨d, hdWF, hdOut, hdLen, hdMu⟩ :=
      eliminate2_sorted_mu_length
        c hwf
        q p
        hq hp
        hpq hlastQ
        dq dp
    refine ⟨d, hdWF, hdOut, hdLen, ?_⟩
    omega
  · have hqp : q < p := by omega
    exact
      eliminate2_sorted_mu_length
        c hwf
        p q
        hp hq
        hqp hlastP
        dp dq

end L4R3Eliminate2Counts
