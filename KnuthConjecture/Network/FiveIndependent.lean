import KnuthConjecture.Network.CycleSignals
import KnuthConjecture.Network.CycleTable
import KnuthConjecture.Network.SixBasis
import KnuthConjecture.Small.KnuthFiveExact

set_option autoImplicit false

/-! # The noncritical five-dimensional cube, including cyclic systems -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality KnuthMenu

variable {σ : State145} {n : Net} {p d : Nat}

private theorem cube_test (hi : Inst37 σ) (hm : σ.Re.length = 5)
    (hu : ¬Balanced σ) (ho : Opt σ.Dom (target σ) (Input σ) n)
    (he : n.X.length = 5) {a : Nat → Nat} (ha : Reads σ n a)
    (hs : Spans σ n a) (hd : σ.Fp.length = 5) (hg : n.G.length ≤ d)
    (hcost : (places n.X n.R).length ≤ p) : TableSearch.cube p d = true := by
  have nc := nonconstant hi (show 0 < phi11 σ by rw [phi11, hi.noAux, hd, hm]; decide)
  have hn := ha.nd ho nc
  have sub (j) (hj : j ∈ n.X.map a) : j ∈ σ.Re := by
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hj
    exact real_of_mem hi (ha _ hi').1
  have hp := perm_of_nodup_subset145 _ _ hn sub (by simp [he, hm])
  have free : FreeOn σ (n.X.map a) := freeOn_of_ann
    (by simpa only [List.map_map, Function.comp_def, Spans] using hs) (by simp [he, hd])
  obtain ⟨b, c, hc⟩ := orientation σ
  have hcrit : c = true := by
    cases c
    · obtain ⟨x, hx, hx'⟩ := free (fun _ => false)
      obtain ⟨y, hy, hy'⟩ := free (fun _ => true)
      apply (hu (balanced_of_shift (inst11_of_inst37 hi) hc.zero (difference_direction hx hy) ?_)).elim
      exact fun i hi' => by simp [xorDir, hx' _ (hp.mem_iff.mpr hi'), hy' _ (hp.mem_iff.mpr hi')]
    rfl
  subst c
  let X := [0,1,2,3,4].map column
  let P := n.R.flatten.contains
  let U := n.X.filter P
  let W := n.X.filter (fun i => !P i)
  have hU : (U ++ W).Perm n.X := List.filter_append_perm P n.X
  have hl : U.length ≤ p := by
    refine Nat.le_trans (nodup_length_le145 _ _ (ho.run.lin.inputs.filter P) ?_) hcost
    intro i hi'
    have hh := List.mem_filter.mp hi'
    exact places.mem.mpr ⟨List.contains_iff_mem.mp hh.2, hh.1⟩
  have perm := (hU.map a).trans hp
  obtain ⟨f, hf⟩ := Six.label_list (perm.nodup_iff.mpr hi.normal.Renodup)
    (V := X) (by rw [perm.length_eq, hm]; rfl)
  have hx : X.Perm (σ.Re.map f) := hf ▸ perm.map f
  obtain ⟨e, he'⟩ := hc.table (inst11_of_inst37 hi) f hx (by
    intro i _
    obtain ⟨x, hx, ha⟩ := free.oriented b (fun j => (f j).testBit i)
    exact ⟨_, hx, fun j hj => ha j (hp.mem_iff.mpr hj)⟩)
  have hw : Displays e n.v n.X (f ∘ a) := fun j hj =>
    (he' _ (real_of_mem hi (ha j hj).1)).same (ha j hj).2
  apply pool ho nc hg
  apply hw.linear ho.run
  · intro j hj
    exact hx.mem_iff.mpr (List.mem_map.mpr ⟨_, real_of_mem hi (ha j hj).1, rfl⟩)
  intro j hj
  obtain ⟨hr, hj⟩ := places.mem.mp hj
  have ht : j ∈ U := List.mem_filter.mpr ⟨hj, List.contains_iff_mem.mpr hr⟩
  change f (a j) ∈ X.take p
  rw [← hf, List.map_append, List.map_append, List.take_append, List.take_of_length_le
    (by simpa using hl : ((U.map a).map f).length ≤ p)]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, ht, rfl⟩, rfl⟩)

#print axioms cube_test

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
    rw [knuthK, knuthDelta, if_neg hne] at hd'
    rw [List.length_nil] at hd
    omega
  have := hop.run.gates
  have := length_wide hop.run.wide
  by_cases hc : n.G.length ≤ 4
  · exact Bool.false_ne_true (cube_four.symm.trans (cube_test hi hm hu hop len ha hs hf hc
      (by omega)))
  exact Bool.false_ne_true (cube_three.symm.trans (cube_test hi hm hu hop len ha hs hf
    (by omega) (by omega)))

#print axioms five_independent

end KnuthNet
