import KnuthConjecture.Small.L4R4Gate0BranchingCollision
import KnuthConjecture.Small.L4R4PrivateSourceBranch

set_option autoImplicit false
namespace L4R4SecondReaderAND
open L4Canonical
open L4Parity
open L4R4TwoLeafFirstRootEscape

/-- A mixed AND as the second reader of an escaping leaf is impossible when
the retained first branching root has positive index. The other AND operand
is either private, where the deletion wave applies, or the root itself, where
XOR-to-AND fusion contradicts uniqueness of the branching XOR. -/
theorem positive_root_mixed_and_second_reader_impossible
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root i j u s : Nat} {bias a b cc : Bool}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hij : i ≠ j)
    (hu : u < 4)
    (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2)
    (hs : s < c.length)
    (hsNeRoot : s ≠ root)
    (hsReadsU :
      (c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD s GATE_DEFAULT).rhs = Wire.inp u)
    (hsFn : (c.getD s GATE_DEFAULT).fn = GateFn.andLike a b cc) :
    False := by
  have hrootReadsU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u := by
    rcases huLeaf with hui | huj
    · left
      simpa [hui] using hrootL
    · right
      simpa [huj] using hrootR

  obtain ⟨g, hg, hsource, hgPrivateOrRoot⟩ :=
    and_second_reader_root_pos_other_source_private_or_root
      c hcan hnoAnd hroot hrootPos hrootFn hrootDeg
      hu huDeg hrootReadsU hs hsNeRoot hsReadsU hsFn
  rcases hgPrivateOrRoot with hgPrivate | hgRoot
  · exact
      L4R4PrivateSourceBranch.and_second_reader_private_source_branch_impossible
        c hcan hroot hrootFn hrootDeg
        hij hrootL hrootR
        hu huLeaf hs hsNeRoot hsFn hsource hg hgPrivate
  · subst g
    have hBX : BX c = 1 :=
      and_second_reader_root_pos_forces_BX_one
        c hcan hnoAnd hroot hrootPos hrootFn hrootDeg
        hu huDeg hrootReadsU hs hsNeRoot hsReadsU hsFn
    have hsource' :
        ((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∧
         (c.getD s GATE_DEFAULT).rhs = Wire.gate root) ∨
        ((c.getD s GATE_DEFAULT).lhs = Wire.gate root ∧
         (c.getD s GATE_DEFAULT).rhs = Wire.inp u) := by
      rcases hsource with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.2, h.1⟩
    exact canonical40_mixed_and_branching_source_collision_impossible
      c hcan hroot hBX hrootFn hrootDeg hrootL hrootR hs hsFn
      huLeaf hsource'

/-- For a positive-index retained root, the second actual reader of its
escaping primary leaf must be XOR. The mixed-AND alternative was eliminated
above. -/
theorem positive_root_escaping_leaf_second_reader_is_xor
    (c : Circuit) (hcan : Canonical40 c) (hnoAnd : NoInputAND c)
    {root u : Nat} {bias : Bool}
    (hroot : root + 1 < c.length)
    (hrootPos : 0 < root)
    (hrootFn : (c.getD root GATE_DEFAULT).fn = GateFn.xorLike bias)
    (hrootDeg : gateOutDeg c root = 2)
    (hfirst : ∀ k : Nat, ∀ a : Bool, k < root →
      (c.getD k GATE_DEFAULT).fn = GateFn.xorLike a →
      gateOutDeg c k = 1)
    {i j : Nat}
    (hij : i ≠ j)
    (hrootL : (c.getD root GATE_DEFAULT).lhs = Wire.inp i)
    (hrootR : (c.getD root GATE_DEFAULT).rhs = Wire.inp j)
    (hu : u < 4) (huLeaf : u = i ∨ u = j)
    (huDeg : inpOutDeg c u = 2) :
    ∃ s sbias,
      s < c.length ∧ s ≠ root ∧
      ((c.getD s GATE_DEFAULT).lhs = Wire.inp u ∨
       (c.getD s GATE_DEFAULT).rhs = Wire.inp u) ∧
      (c.getD s GATE_DEFAULT).fn = GateFn.xorLike sbias := by
  have hrootReadsU :
      (c.getD root GATE_DEFAULT).lhs = Wire.inp u ∨
      (c.getD root GATE_DEFAULT).rhs = Wire.inp u := by
    rcases huLeaf with hui | huj
    · left
      simpa [hui] using hrootL
    · right
      simpa [huj] using hrootR
  obtain ⟨s, hs, hsNeRoot, hsReadsU, hkind⟩ :=
    second_reader_xor_or_mixed_and
      c hcan hnoAnd u root huDeg (by omega)
      (R1Star.refsInpB_true_of_reads _ _ hrootReadsU) hfirst
  rcases hkind with hxor | hand
  · rcases hxor with ⟨sbias, hfn, _⟩
    exact ⟨s, sbias, hs, hsNeRoot, hsReadsU, hfn⟩
  · rcases hand with ⟨a, b, cc, _g, hsFn, _hg, _hshape, _hsource⟩
    exact False.elim
      (positive_root_mixed_and_second_reader_impossible
        c hcan hnoAnd hroot hrootPos hrootFn hrootDeg
        hrootL hrootR hij hu huLeaf huDeg
        hs hsNeRoot hsReadsU hsFn)

/-- Equal gate evaluations under shared predecessor values imply equal runs. -/
theorem runCircuitAux_eq_of_gatewise
    (c : Circuit) :
    ∀ (x y : Nat → Bool),
      (∀ gd : GateDef, gd ∈ c → ∀ prior : List Bool,
        evalGate gd.fn (getWire x prior gd.lhs)
          (getWire x prior gd.rhs) =
        evalGate gd.fn (getWire y prior gd.lhs)
          (getWire y prior gd.rhs)) →
      ∀ prior : List Bool,
        runCircuitAux x prior c = runCircuitAux y prior c := by
  induction c with
  | nil =>
      intro x y _ prior
      rfl
  | cons gd rest ih =>
      intro x y hgate prior
      let vx := evalGate gd.fn (getWire x prior gd.lhs)
        (getWire x prior gd.rhs)
      let vy := evalGate gd.fn (getWire y prior gd.lhs)
        (getWire y prior gd.rhs)
      have hstep : vx = vy := hgate gd (by simp) prior
      have htail :
          ∀ gd' : GateDef, gd' ∈ rest → ∀ z : List Bool,
            evalGate gd'.fn (getWire x z gd'.lhs)
              (getWire x z gd'.rhs) =
            evalGate gd'.fn (getWire y z gd'.lhs)
              (getWire y z gd'.rhs) := by
        intro gd' hmem z
        exact hgate gd' (by simp [hmem]) z
      have hrec := ih x y htail (prior ++ [vy])
      change vx :: runCircuitAux x (prior ++ [vx]) rest =
        vy :: runCircuitAux y (prior ++ [vy]) rest
      rw [hstep]
      exact congrArg (List.cons vy) hrec

/-- The gatewise run congruence at the circuit output. -/
theorem circuitOutput_eq_of_gatewise
    (c : Circuit) (x y : Nat → Bool)
    (hgate :
      ∀ gd : GateDef, gd ∈ c → ∀ prior : List Bool,
        evalGate gd.fn (getWire x prior gd.lhs)
          (getWire x prior gd.rhs) =
        evalGate gd.fn (getWire y prior gd.lhs)
          (getWire y prior gd.rhs)) :
    circuitOutput c x = circuitOutput c y := by
  unfold circuitOutput
  rw [runCircuitAux_eq_of_gatewise c x y hgate []]

end L4R4SecondReaderAND
