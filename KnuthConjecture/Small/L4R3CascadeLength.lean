import KnuthConjecture.Small.L4R3Antichain
import KnuthConjecture.Small.L4R3EliminationAdapter
import KnuthConjecture.Small.L4SixGateActualSlack

set_option autoImplicit false
namespace L4R3CascadeLength
open L4Canonical
open L4R3Antichain
open L4R3EliminationAdapter
open L4SixGateActualSlack

def BlockedDirectAndAt
    (c : Circuit) (i p : Nat) (block : Bool) : Prop :=
  p < c.length ∧
  ∃ a b cc : Bool,
    (c.getD p GATE_DEFAULT).fn =
      GateFn.andLike a b cc ∧
    (((c.getD p GATE_DEFAULT).lhs = Wire.inp i ∧
        block = a) ∨
     ((c.getD p GATE_DEFAULT).rhs = Wire.inp i ∧
        block = b))

theorem BlockedDirectAndAt.isDirect
    {c : Circuit} {i p : Nat} {block : Bool}
    (h : BlockedDirectAndAt c i p block) :
    IsDirectAndConsumerAt c i p := by
  rcases h with
    ⟨hp, a, b, cc, hfn, hside⟩
  refine
    ⟨hp, a, b, cc, hfn, ?_⟩
  rcases hside with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem fixInput_get_of_lt
    (c : Circuit) (i : Nat) (b : Bool)
    {p : Nat} (hp : p < c.length) :
    let hp' : p < (fixInput i b c).length := by
      simpa [fixInput_length] using hp
    (fixInput i b c).get ⟨p, hp'⟩ =
      fixInputGate i b (c.get ⟨p, hp⟩) := by
  simp [fixInput, List.getElem_map]

/-- An `andLike` gate whose left operand equals its own left control bit
    always evaluates to the constant, regardless of the right operand. -/
private theorem evalGate_andLike_self_left
    (a b cc y : Bool) :
    evalGate (.andLike a b cc) a y = cc := by
  cases a <;> cases b <;> cases cc <;> cases y <;> rfl

/-- Mirror of `evalGate_andLike_self_left` for the right operand. -/
private theorem evalGate_andLike_self_right
    (a b cc x : Bool) :
    evalGate (.andLike a b cc) x b = cc := by
  cases a <;> cases b <;> cases cc <;> cases x <;> rfl

theorem blockedDirectAnd_constant_after_fix
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {i p : Nat} {block : Bool}
    (hblock : BlockedDirectAndAt c i p block) :
    ∃ out : Bool,
      ∀ x : Nat → Bool,
        (runCircuitAux x [] (fixInput i block c)).getD p false =
          out := by
  rcases hblock with
    ⟨hp, a, b, cc, hfnD, hside⟩
  have hp' :
      p < (fixInput i block c).length := by
    simpa [fixInput_length] using hp
  have hwf' :
      WFFrom 0 (fixInput i block c) :=
    WFFrom_fixInput 0 i block c hwf
  have hgetD :
      c.getD p GATE_DEFAULT =
        c.get ⟨p, hp⟩ :=
    getD_eq_get_of_lt
      c p hp GATE_DEFAULT
  have hfix :
      (fixInput i block c).get ⟨p, hp'⟩ =
        fixInputGate i block
          (c.get ⟨p, hp⟩) :=
    fixInput_get_of_lt c i block hp
  have hself :
      ∀ x : Nat → Bool,
        (runCircuitAux x []
            (fixInput i block c)).getD p false =
          evalGate
            ((fixInput i block c).get
              ⟨p, hp'⟩).fn
            (getWire x
              (runCircuitAux x []
                (fixInput i block c))
              ((fixInput i block c).get
                ⟨p, hp'⟩).lhs)
            (getWire x
              (runCircuitAux x []
                (fixInput i block c))
              ((fixInput i block c).get
                ⟨p, hp'⟩).rhs) :=
    fun x =>
      runCircuitAux_getD_self
        x (fixInput i block c)
        hwf' p hp'
  have hfn :
      (c.get ⟨p, hp⟩).fn =
        GateFn.andLike a b cc := by
    rw [← hgetD]
    exact hfnD
  refine ⟨cc, ?_⟩
  intro x
  rw [hself x, hfix]
  rcases hside with hleft | hright
  · have hl :
        (c.get ⟨p, hp⟩).lhs =
          Wire.inp i := by
      rw [← hgetD]
      exact hleft.1
    have hba : block = a := hleft.2
    subst block
    simp only [fixInputGate, hfn]
    rw [hl]
    simp only [fixInputWire, getWire]
    let t :=
      getWire x
        (runCircuitAux x []
          (fixInput i a c))
        (fixInputWire i a
          (c.get ⟨p, hp⟩).rhs)
    change
      evalGate (.andLike a b cc) a t = cc
    exact evalGate_andLike_self_left a b cc t
  · have hr :
        (c.get ⟨p, hp⟩).rhs =
          Wire.inp i := by
      rw [← hgetD]
      exact hright.1
    have hbb : block = b := hright.2
    subst block
    simp only [fixInputGate, hfn]
    rw [hr]
    simp only [fixInputWire, getWire]
    let t :=
      getWire x
        (runCircuitAux x []
          (fixInput i b c))
        (fixInputWire i b
          (c.get ⟨p, hp⟩).lhs)
    change
      evalGate (.andLike a b cc) t b = cc
    exact evalGate_andLike_self_right a b cc t

theorem fixInput_preserves_gate_read
    (c : Circuit)
    (i : Nat) (b : Bool)
    {q p : Nat}
    (hq : q < c.length)
    (hread : ReadsGateAt c q p) :
    ReadsGateAt (fixInput i b c) q p := by
  have hq' :
      q < (fixInput i b c).length := by
    simpa [fixInput_length] using hq
  have hget :
      (fixInput i b c).getD q GATE_DEFAULT =
        fixInputGate i b
          (c.getD q GATE_DEFAULT) := by
    rw [getD_eq_get_of_lt
          (fixInput i b c) q hq'
          GATE_DEFAULT]
    rw [getD_eq_get_of_lt
          c q hq GATE_DEFAULT]
    rw [fixInput_get_of_lt c i b hq]
  unfold ReadsGateAt at hread ⊢
  rw [hget]
  rcases hread with h | h
  · left
    simp only [fixInputGate]
    rw [h]
    rfl
  · right
    simp only [fixInputGate]
    rw [h]
    rfl

theorem eliminate3_sorted_length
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
    ∃ c3 : Circuit,
      WFFrom 0 c3 ∧
      (∀ x : Nat → Bool,
        circuitOutput c3 x =
          circuitOutput c x) ∧
      c3.length + 3 = c.length := by
  obtain
    ⟨c1, hwf1, _hmu1, hrun1,
      hlen1, _hcontent1⟩ :=
    eliminate_step_allX
      c hwf p1 h1 d1
  have h2' : p2 < c1.length := by omega
  have h3' : p3 < c1.length := by omega
  have hlast2 :
      p2 + 1 < c1.length := by omega
  have d2' : DegenAllX c1 p2 :=
    DegenAllX_transport
      c c1 p1 p2 h12 hrun1 d2
  have d3' : DegenAllX c1 p3 :=
    DegenAllX_transport
      c c1 p1 p3 (by omega) hrun1 d3
  obtain
    ⟨c2, hwf2, _hmu2, hrun2,
      hlen2, _hcontent2⟩ :=
    eliminate_step_allX
      c1 hwf1 p2 h2' d2'
  have h3'' : p3 < c2.length := by omega
  have hlast3 :
      p3 + 1 < c2.length := by omega
  have d3'' : DegenAllX c2 p3 :=
    DegenAllX_transport
      c1 c2 p2 p3 h23 hrun2 d3'
  obtain
    ⟨c3, hwf3, _hmu3, hrun3,
      hlen3, _hcontent3⟩ :=
    eliminate_step_allX
      c2 hwf2 p3 h3'' d3''
  refine ⟨c3, hwf3, ?_, by omega⟩
  intro x
  have hlenx :
      (runCircuitAux x [] c).length =
        c.length :=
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
    rw [removeAt_length p2 _
      (by omega)]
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

theorem eliminate3_allX_length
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
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length + 3 = c.length := by
  rcases Nat.lt_or_ge posP posQ with
    hPQ | hPQge
  · exact
      eliminate3_sorted_length
        c hwf
        posR posQ posP
        hposR hposQ hposP
        hqr hPQ hlastR
        hdegR hdegQ hdegP
  · rcases Nat.lt_or_ge posP posR with
      hPR | hPRge
    · have hQP : posQ < posP := by omega
      exact
        eliminate3_sorted_length
          c hwf
          posR posP posQ
          hposR hposP hposQ
          hPR hQP hlastR
          hdegR hdegP hdegQ
    · have hRP : posR < posP := by omega
      exact
        eliminate3_sorted_length
          c hwf
          posP posR posQ
          hposP hposR hposQ
          hRP hqr hlastP
          hdegP hdegR hdegQ

theorem elimination_step_cascade_length
    (c : Circuit) (hwf : WFFrom 0 c)
    (posQ posP posR : Nat)
    (hposQ : posQ < c.length)
    (hposP : posP < c.length)
    (hposR : posR < c.length)
    (hneQP : posQ ≠ posP)
    (hnePR : posP ≠ posR)
    (hlastQ : posQ + 1 < c.length)
    (hlastP : posP + 1 < c.length)
    (hlastR : posR + 1 < c.length)
    (out : Bool)
    (hout :
      ∀ x : Nat → Bool,
        (runCircuitAux x [] c).getD
          posQ false = out)
    (hdegP : DegenAllX c posP)
    (href :
      (c.getD posR GATE_DEFAULT).lhs =
          Wire.gate posQ ∨
      (c.getD posR GATE_DEFAULT).rhs =
          Wire.gate posQ) :
    ∃ d : Circuit,
      WFFrom 0 d ∧
      (∀ x : Nat → Bool,
        circuitOutput d x =
          circuitOutput c x) ∧
      d.length + 3 = c.length := by
  have hgetR :
      c.getD posR GATE_DEFAULT =
        c.get ⟨posR, hposR⟩ :=
    getD_eq_get_of_lt
      c posR hposR GATE_DEFAULT
  have href' :
      (c.get ⟨posR, hposR⟩).lhs =
          Wire.gate posQ ∨
      (c.get ⟨posR, hposR⟩).rhs =
          Wire.gate posQ := by
    rwa [← hgetR]
  have hqr :
      posQ < posR :=
    lt_of_refsGate
      c hwf posQ posR hposR href'
  have hdegQ :
      DegenAllX c posQ :=
    Or.inl ⟨out, hout⟩
  have hdegR :
      DegenAllX c posR :=
    cascade_degenAllX
      c hwf posQ out hout
      posR hposR href'
  exact
    eliminate3_allX_length
      c hwf
      posQ posP posR
      hqr
      hposQ hposP hposR
      hneQP hnePR
      hlastQ hlastP hlastR
      hdegQ hdegP hdegR

theorem directAnd_degen_after_fix
    (c : Circuit)
    (hwf : WFFrom 0 c)
    {i p : Nat} {block : Bool}
    (hp : IsDirectAndConsumerAt c i p) :
    DegenAllX (fixInput i block c) p := by
  rcases hp with
    ⟨hpLt, a, b, cc, hfn, hrefD⟩
  have hget :
      c.getD p GATE_DEFAULT =
        c.get ⟨p, hpLt⟩ :=
    getD_eq_get_of_lt
      c p hpLt GATE_DEFAULT
  have href :
      (c.get ⟨p, hpLt⟩).lhs =
          Wire.inp i ∨
      (c.get ⟨p, hpLt⟩).rhs =
          Wire.inp i := by
    rwa [← hget]
  exact
    fixInput_degenAllX
      i block c hwf
      p hpLt href

end L4R3CascadeLength
