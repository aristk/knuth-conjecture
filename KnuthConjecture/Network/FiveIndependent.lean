import KnuthConjecture.Network.CycleSignals
import KnuthConjecture.Network.CycleTable
import KnuthConjecture.Network.SignedInputs
import KnuthConjecture.Small.KnuthFiveExact

set_option autoImplicit false

/-! # The noncritical five-dimensional cube, including cyclic systems -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality KnuthMenu

variable {σ : State145} {n : Net} {a : Nat → Nat}

/-- A primary outside the linear system is a leaf of the formula. Its
    derivative has no period moving another sign. -/
private theorem not_formula (hi : Inst37 σ) (hm : σ.Re.length = 5)
    (hu : ¬Balanced σ) (ho : Opt σ.Dom (target σ) (Input σ) n)
    (he : n.X.length = 5) (ha : Reads σ n a)
    (hd : σ.Fp.length = 5) (hg : n.G.length ≤ 4)
    (hcost : (places n.X n.R).length ≤ 4) : False := by
  have nc := nonconstant hi (show 0 < phi11 σ by rw [phi11, hi.noAux, hd, hm]; decide)
  have full := cube_free hi (hm.trans hd.symm)
  obtain ⟨b, c, hc⟩ := orientation σ
  have hcrit : c = true := by
    cases c
    · obtain ⟨x, hx, hx'⟩ := full (fun _ => false)
      obtain ⟨y, hy, hy'⟩ := full (fun _ => true)
      apply (hu (balanced_of_shift (inst11_of_inst37 hi) hc.zero (difference_direction hx hy) ?_)).elim
      exact fun i hi' => by simp [xorDir, hx' _ hi', hy' _ hi']
    rfl
  subst c
  obtain ⟨q, hq, out⟩ : ∃ q ∈ n.X, q ∉ n.R.flatten := by
    apply Classical.byContradiction
    intro none
    have le := nodup_length_le145 n.X (places n.X n.R) ho.run.lin.inputs (fun i hi' =>
      places.mem.mpr ⟨Classical.byContradiction fun ht => none ⟨i, hi', ht⟩, hi'⟩)
    omega
  obtain ⟨x, hx, ex⟩ := full (fun _ => false)
  obtain ⟨y, hy, ey⟩ := full (fun j => decide (j = a q))
  let z := xorDir x y
  have real := real_of_mem hi (ha q hq).1
  have solo : Solo σ (a q) z := by
    refine ⟨real, difference_direction hx hy, ?_, ?_⟩
    · simp [z, xorDir, ex _ real, ey _ real]
    intro i hi' ne
    simp [z, xorDir, ex _ hi', ey _ hi', ne]
  obtain ⟨U, act, subU⟩ := active_part ho nc
  obtain ⟨dim, shifts⟩ := act.basis hi (fun hb => (hu hb).elim) (by omega) (fun i hi' => ho.affine _ (subU i hi'))
  have len := act.length
  have leaf : q ∈ U := by
    have useP : q ∈ n.P := (List.mem_append.mp (ho.used q hq)).resolve_left out
    have ref := (mem_ports.mp useP).1
    exact (List.mem_append.mp (act.chain.cover _ ref)).resolve_right
      (ho.run.chain.sep (List.mem_append_left _ hq))
  have still : Formula.Apart σ n.v U q z := by
    intro j hj ne u hu'
    have hv := dom_translate hu' solo.shift
    have inputs (t) (ht : t ∈ n.X) (nt : t ≠ q) :
        n.v u t = n.v (xorDir u z) t := by
      exact bxor_false145 ((ha.delta solo.shift hu' _ ht).trans (solo.rest _
        (real_of_mem hi (ha t ht).1) (fun eq => nt (ha.injective ho nc ht hq eq))))
    exact (show xor (n.v u j) (n.v (xorDir u z) j) = false by
      rw [ho.run.other_wires hq out hu' hv inputs j (subU _ hj) ne, Bool.xor_self])
  let W := fun w : Bits => w (a q) = false ∧ w ≠ (fun _ => false)
  have other (i) (hi' : i ∈ U) (ne : i ≠ q) :
      ∃ w, W w ∧ Shift σ w ∧ Formula.Apart σ n.v U i w := by
    obtain ⟨w, hw, move⟩ := shifts (by omega) (fun j => decide (j = i))
    have fix : w (a q) = false :=
      (ha.delta hw hx _ hq).symm.trans ((move q leaf _ hx).trans (decide_eq_false (Ne.symm ne)))
    refine ⟨w, ⟨fix, ?_⟩, hw, ?_⟩
    · intro hz
      have := move i hi' _ hx
      have e : xorDir x w = x := by funext j; simp [xorDir, hz]
      simp [e] at this
    intro j hj nj t ht
    exact (move j hj t ht).trans (decide_eq_false nj)
  rcases Formula.leaf act (by omega) solo.shift leaf (ha q hq).2 still other with hun | ⟨w, hw, sh, per⟩
  · exact solo.not_unate hi hm full hc hun
  apply hw.2
  apply sh.zero_of_real hi
  intro j hj
  by_cases eq : j = a q
  · exact eq.symm ▸ hw.1
  exact solo.rigid_derivative hi hm full hc per j hj eq

#print axioms not_formula

theorem five_independent (hi : Inst37 σ) (hf : σ.Fp.length = 5) (hm : σ.Re.length = 5) :
    Sharp σ := by
  intro _ _ hu t ht
  have hp : phi11 σ = 20 := by rw [phi11, hi.noAux, hf, hm]; rfl
  have nc := nonconstant hi (by omega)
  apply Int.le_of_not_gt
  intro bad
  obtain ⟨m, ho, hb, hv⟩ := ht.best nc
  obtain ⟨n, hop, _, _, he, _, _, hy⟩ := ho.toOpt.peel hb nc
  obtain ⟨a, ha⟩ := hop.src.reads
  have := (hop.fit ht.inst).two_inputs hi (by omega)
  have hs := ha.span hop.run hi (by omega) (.inl (by omega))
  have sub (j) (hj : j ∈ n.X.map a) : j ∈ σ.Re := by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hj
    exact real_of_mem hi (ha _ hi').1
  have hh := nodup_length_le145 _ _ (ha.nd hop nc) sub
  rw [List.length_map] at hh
  have := hs.length
  have len : n.X.length = 5 := by omega
  have hv' : n.price ≤ t.price := Nat.le_trans (Nat.le_of_eq he) hv
  have hg : n.gates ≤ 9 := by change n.gates + n.X.length ≤ t.price at hv'; omega
  obtain ⟨U, hU, subset⟩ := active_part hop nc
  have := hU.rank hi hu (by omega) (fun i hi' => hop.affine _ (subset i hi'))
  rcases hy with hy | ⟨hr, hl⟩
  · have hy' := hop.run.lin.square.size
    rw [hy, List.length_nil] at hy'
    have hG : n.gates = n.G.length := by
      simp [Net.gates, List.eq_nil_of_length_eq_zero hy']
    obtain ⟨e, r, he, ha', heq, hcrit⟩ := independent_mod hi (by omega)
    obtain ⟨d, hw, hd, he'⟩ := hop.run.chain.compile hop.live
      (List.ne_nil_of_length_pos (by omega)) hop.run.sound hop.run.result he (c := []) trivial (by
        intro i hi'
        have hmem : i ∈ n.X := by simpa [Net.U, hy] using hi'
        obtain ⟨j, hj⟩ := ha' _ (ha _ hmem).1
        exact ⟨.inp j, trivial, hj.trans ((ha i hmem).2.pull he).symm⟩)
    have hd' := KnuthFiveExact.kLower_five r d hw (fun x => (he' x).trans (hf ▸ heq x))
    have hne : (5 + r) % 3 ≠ 0 := fun h => hu (hcrit (by omega))
    rw [knuthK, knuthDelta, ite_eq_right hne] at hd'
    rw [List.length_nil] at hd
    omega
  have := hop.run.gates
  have := length_wide hop.run.wide
  by_cases hc : n.G.length ≤ 4
  · exact not_formula hi hm hu hop len ha hf hc (by omega)
  exact hop.no_three_positions hi hf hm ha len (by omega) (by omega) (by omega)

#print axioms five_independent

end KnuthNet
