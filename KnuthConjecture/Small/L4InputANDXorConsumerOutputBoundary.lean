import KnuthConjecture.Small.L4InputANDXorConsumerFrontier

set_option autoImplicit false
namespace L4InputANDXorConsumerOutputBoundary
open L4Canonical
open L4Structural
open L4ActualGraphCounts
open L4SixGateActualSlack
open L4R3CascadeLength
open L4InputANDXorConsumerForcedThird
open L4InputANDXorConsumerFrontier
open L4R3Antichain
open L4R3ReplaceGateAt

/-- Topological order for a direct gate read. -/
private theorem read_before
    (c : Circuit) (hwf : WFFrom 0 c)
    {r s : Nat}
    (hs : s < c.length)
    (hread : ReadsGateAt c s r) :
    r < s := by
  have hlocal := WFFrom_getD_local 0 c hwf s hs
  rcases hread with hl | hr
  · have h := hlocal.1
    rw [hl] at h
    simpa [wireRefOk] using h
  · have h := hlocal.2
    rw [hr] at h
    simpa [wireRefOk] using h

/-- If the output XOR directly reads a primary input, then its OTHER source
is forced to be gate 4.  Gate 4 is internal and live; the only possible
consumer after gate 4 in a six-gate circuit is the output gate itself.
Since one output port is already the primary input, the other port must be
`.gate 4`. -/
theorem canonical40_output_xor_raw_reader_other_gate4
    (c : Circuit) (hcan : Canonical40 c)
    {r i : Nat} {a : Bool}
    (_hr : r < c.length)
    (hlast : r + 1 = c.length)
    (_hfn : (c.getD r GATE_DEFAULT).fn = GateFn.xorLike a)
    (hreadI :
      (c.getD r GATE_DEFAULT).lhs = .inp i ∨
      (c.getD r GATE_DEFAULT).rhs = .inp i) :
    ((c.getD r GATE_DEFAULT).lhs = .inp i ∧
      (c.getD r GATE_DEFAULT).rhs = .gate 4) ∨
    ((c.getD r GATE_DEFAULT).rhs = .inp i ∧
      (c.getD r GATE_DEFAULT).lhs = .gate 4) := by
  have hlen : c.length = 6 := hcan.1.2.2
  have hr5 : r = 5 := by omega
  have hred : GraphReduced 4 c :=
    graphReduced_of_sixGateMOD3_4 0 (by omega) c hcan.1
  have hlive4 : 0 < gateOutDeg c 4 :=
    hred.gates_live 4 (by omega)
  obtain ⟨s, hs, hsread⟩ :=
    exists_gate_consumer_of_outDeg_pos c hlive4
  have h4s : 4 < s :=
    read_before c hcan.1.1 hs hsread
  have hs5 : s = 5 := by omega
  have hread4 : ReadsGateAt c r 4 := by
    rw [hr5, ← hs5]
    exact hsread
  rcases hreadI with hiL | hiR <;>
    rcases hread4 with h4L | h4R
  · rw [hiL] at h4L
    cases h4L
  · exact Or.inl ⟨hiL, h4R⟩
  · exact Or.inr ⟨hiR, h4L⟩
  · rw [hiR] at h4R
    cases h4R

/-- An output XOR which reads `x_i` and gate 4 cannot also directly read a
DIFFERENT primary input `x_j`. -/
theorem canonical40_output_xor_raw_reader_not_other_input
    (c : Circuit) (hcan : Canonical40 c)
    {r i j : Nat} {a : Bool}
    (hr : r < c.length)
    (hlast : r + 1 = c.length)
    (hfn : (c.getD r GATE_DEFAULT).fn = GateFn.xorLike a)
    (hreadI :
      (c.getD r GATE_DEFAULT).lhs = .inp i ∨
      (c.getD r GATE_DEFAULT).rhs = .inp i)
    (hij : i ≠ j) :
    ¬ ((c.getD r GATE_DEFAULT).lhs = .inp j ∨
       (c.getD r GATE_DEFAULT).rhs = .inp j) := by
  intro hreadJ
  obtain hshape :=
    canonical40_output_xor_raw_reader_other_gate4
      c hcan hr hlast hfn hreadI
  rcases hshape with hLR | hRL
  · rcases hreadJ with hjL | hjR
    · have heq : Wire.inp i = Wire.inp j := hLR.1.symm.trans hjL
      cases heq
      exact hij rfl
    · rw [hLR.2] at hjR
      cases hjR
  · rcases hreadJ with hjL | hjR
    · rw [hRL.2] at hjL
      cases hjL
    · have heq : Wire.inp i = Wire.inp j := hRL.1.symm.trans hjR
      cases heq
      exact hij rfl

/-- Shared symmetric core of `canonical40_all_true_forces_named_consumer_output`:
if the second reader `ra` of raw input `a` is the output gate, then the second
reader `rb` of a distinct raw input `b` cannot equal it, so `p, q, rb` are three
distinct internal degenerate gates once the AND is blocked at `b = true` --
contradicting the 4-gate lower bound for `MOD 3 2 3`. -/
private theorem all_true_output_boundary_contra
    (c : Circuit) (hcan : Canonical40 c)
    {p q a b ra rb : Nat} {ara : Bool}
    (hpq : p < q) (hq : q < c.length)
    (hb : b < 4) (hab : a ≠ b)
    (hBlockB : BlockedDirectAndAt c b p true)
    (hqread : ReadsGateAt c q p)
    (hra : ra < c.length) (hraq : ra ≠ q)
    (hraFn : (c.getD ra GATE_DEFAULT).fn = GateFn.xorLike ara)
    (hraRead :
      (c.getD ra GATE_DEFAULT).lhs = .inp a ∨
      (c.getD ra GATE_DEFAULT).rhs = .inp a)
    (hraOut : ra + 1 = c.length)
    (hrb : rb < c.length) (hrbp : rb ≠ p) (hrbq : rb ≠ q)
    (hrbRead :
      (c.getD rb GATE_DEFAULT).lhs = .inp b ∨
      (c.getD rb GATE_DEFAULT).rhs = .inp b) :
    False := by
  have hrbra : rb ≠ ra := by
    intro heq
    subst rb
    exact
      (canonical40_output_xor_raw_reader_not_other_input
        c hcan hra hraOut hraFn hraRead hab) hrbRead
  have hqInternal : q + 1 < c.length := by
    have hqra : q ≠ ra := fun h => hraq h.symm
    omega
  have hrbInternal : rb + 1 < c.length := by omega
  have hp : p < c.length := by omega
  have hpInternal : p + 1 < c.length := by omega
  exact
    true_blocked_three_distinct_internal_impossible
      c hcan hb hBlockB hpq hq hqread
      hrb hrbp hrbq hpInternal hqInternal hrbInternal hrbRead

/-- In the all-TRUE polarity branch the boundary disjunction from
`canonical40_all_true_forces_output_boundary` sharpens to `q = output`.

If `ri` were output, it cannot equal `rj` by the previous lemma, because
`ri` reads `x_i` while `rj` reads the distinct `x_j`.  Thus `q` and `rj`
are both internal.  Blocking the AND at `x_j=true` makes exactly the three
internal gates `p,q,rj` degenerate, contradicting the 4-gate lower bound
for `MOD 3 2 3`.  The `rj = output` case is symmetric. -/
theorem canonical40_all_true_forces_named_consumer_output
    (c : Circuit) (hcan : Canonical40 c)
    {p q i j ri rj : Nat} {cc aq ari arj : Bool}
    (hpq : p < q) (hq : q < c.length)
    (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (hfn : (c.getD p GATE_DEFAULT).fn = GateFn.andLike true true cc)
    (hL : (c.getD p GATE_DEFAULT).lhs = .inp i)
    (hR : (c.getD p GATE_DEFAULT).rhs = .inp j)
    (hqfn : (c.getD q GATE_DEFAULT).fn = GateFn.xorLike aq)
    (hqread : ReadsGateAt c q p)
    (hri : ri < c.length) (hrip : ri ≠ p) (hriq : ri ≠ q)
    (hriFn : (c.getD ri GATE_DEFAULT).fn = GateFn.xorLike ari)
    (hriRead :
      (c.getD ri GATE_DEFAULT).lhs = .inp i ∨
      (c.getD ri GATE_DEFAULT).rhs = .inp i)
    (hrj : rj < c.length) (hrjp : rj ≠ p) (hrjq : rj ≠ q)
    (hrjFn : (c.getD rj GATE_DEFAULT).fn = GateFn.xorLike arj)
    (hrjRead :
      (c.getD rj GATE_DEFAULT).lhs = .inp j ∨
      (c.getD rj GATE_DEFAULT).rhs = .inp j) :
    q + 1 = c.length := by
  have hout :=
    canonical40_all_true_forces_output_boundary
      c hcan hpq hq hi hj hfn hL hR hqfn hqread
      hri hrip hriq hriFn hriRead
      hrj hrjp hrjq hrjFn hrjRead
  have hp : p < c.length := by omega
  rcases hout with hqOut | hriOut | hrjOut
  · exact hqOut
  · have hblockJ : BlockedDirectAndAt c j p true :=
      ⟨hp, true, true, cc, hfn, Or.inr ⟨hR, rfl⟩⟩
    exact False.elim
      (all_true_output_boundary_contra c hcan hpq hq hj hij hblockJ hqread
        hri hriq hriFn hriRead hriOut hrj hrjp hrjq hrjRead)
  · have hblockI : BlockedDirectAndAt c i p true :=
      ⟨hp, true, true, cc, hfn, Or.inl ⟨hL, rfl⟩⟩
    exact False.elim
      (all_true_output_boundary_contra c hcan hpq hq hi (Ne.symm hij) hblockI hqread
        hrj hrjq hrjFn hrjRead hrjOut hri hrip hriq hriRead)

end L4InputANDXorConsumerOutputBoundary
