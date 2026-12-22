import KnuthConjecture.Network.Compile
import KnuthConjecture.Network.SignSum
import KnuthConjecture.Network.Kernel

set_option autoImplicit false

/-! # Independent signs and the ordinary MOD 3 lower bound -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality KnuthMenu

variable {σ : State145}

/-- Label the independent coordinates by input positions. -/
theorem label_range (L : List Nat) (hn : L.Nodup) :
    ∃ f : Nat → Nat, (L.map f).Perm (List.range L.length) := by
  induction L with
  | nil => exact ⟨id, by simp⟩
  | cons i L ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨f, hf⟩ := ih hn
    let g k := if k = i then L.length else f k
    have hg : L.map g = L.map f := List.map_congr_left (fun k hk =>
      ite_eq_right (fun e : k = i => hi (e ▸ hk)))
    refine ⟨g, ?_⟩
    rw [List.map_cons, hg, List.length_cons, List.range_succ]
    rw [show g i = L.length by simp [g]]
    exact (List.Perm.cons L.length hf).trans
      (List.perm_append_comm (l₁ := [L.length]) (l₂ := List.range L.length))

theorem range_signs (x : Bits) (n : Nat) :
    ((List.range n).map (fun i => signZ (x i))).sum % 3 =
      ((n : Int) + popcountBelow n x) % 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, popcountBelow_succ_bn]
    unfold signZ at ih
    cases e : x n <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, e, bn, signZ] <;> simp <;> omega

theorem balanced_of_shift (hi : Inst11 σ) (hb : bias σ % 3 = 0)
    {z : Bits} (hz : Shift σ z) (hf : ∀ i ∈ σ.Re, z i = true) : Balanced σ := by
  obtain ⟨v, hv, he, _⟩ := chart_shift (σ := σ) hz
  refine ⟨hb, v, hv, ?_⟩
  intro w hw
  obtain ⟨i, hm, rfl⟩ := List.mem_map.mp ((mem_freq hi _).mp hw)
  exact (he _).trans (hf _ hm)

/-- On independent coordinates we can absorb all sign phases into the
    input map. The constant term determines the residue. -/
theorem independent_mod (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length) :
    ∃ (e : Bits → Bits) (r : Nat), (∀ x, σ.Dom (e x)) ∧
      (∀ i ∈ σ.S, ∃ j, Same (fun _ => True) (coord j) (coord i ∘ e)) ∧
      (∀ x, target σ (e x) = MOD 3 r σ.Fp.length x) ∧
      ((σ.Fp.length + r) % 3 = 0 → Balanced σ) := by
  have hc := inst11_of_inst37 hi
  obtain ⟨f, hf⟩ := label_range σ.Re hi.normal.Renodup
  have mem (i) (hm : i ∈ σ.S) := independent_pivot hc hi.noAux hd hm
  let e (x : Bits) := pt145 σ.Fp σ.dir σ.x0 (fun i => xor (σ.x0 i) (xor (σ.sign i) (x (f i))))
  have he (x) : σ.Dom (e x) := pt145_mem _ _ _ _
  have hx (x i) (hm : i ∈ σ.S) : e x i = xor (σ.sign i) (x (f i)) := by
    simp [e, pt145, lin145_pivot _ _ hi.normal.chart _ _ (mem i hm)]
  let r := ((-(bias σ + σ.Fp.length)) % 3).toNat
  have hr : (r : Int) = (-(bias σ + σ.Fp.length)) % 3 := Int.toNat_of_nonneg (by omega)
  refine ⟨e, r, he, ?_, ?_, ?_⟩
  · intro i hm
    exact ⟨f i, Same.symm (Same.of_phase (b := σ.sign i) (fun x _ => hx x i hm))⟩
  · intro x
    have eq : σ.Re.map (term σ (e x)) = (σ.Re.map f).map (fun i => signZ (x i)) := by
      rw [List.map_map]
      exact List.map_congr_left fun i hm => by
        simp [term, signBit, xorDir, hx x i (hi.normal.realSub i hm)]
    rw [Bool.eq_iff_iff, target_iff hc, eq, sum_map_perm_int145 _ hf, hd, MOD, decide_eq_true_iff]
    have := range_signs x σ.Fp.length
    omega
  intro h0
  apply balanced_of_shift hc (by omega) (difference_direction (he (fun _ => false)) (he (fun _ => true)))
  intro i hm
  simp [xorDir, hx _ i (hi.normal.realSub i hm)]

#print axioms independent_mod

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality KnuthMenu

variable {σ : State145} {n : Net}

theorem Opt.cube_bound (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n)
    (hi : Inst37 σ) (hp : 4 < phi11 σ) (hd : σ.Re.length = σ.Fp.length)
    (hx : n.surplus ≤ 3) (hk : KLower σ.Fp.length) :
    3 * σ.Fp.length ≤ n.gates + 6 ∧ (n.gates + 6 ≤ 3 * σ.Fp.length → Balanced σ) := by
  obtain ⟨e, r, he, ha, heq, hcrit⟩ := independent_mod hi hd
  have ht := varies (inst11_of_inst37 hi) hi.accepting (by omega)
  have hl := (ho.fit (inst11_of_inst37 hi)).two_inputs hi hp
  obtain ⟨d, hw, hlen, hy⟩ := ho.compile hb (ho.no_pair ht hb.normal) hx hl he (by
    intro q hq
    obtain ⟨_, ⟨i, hm, rfl⟩, hs⟩ := ho.src.input q hq
    obtain ⟨j, hj⟩ := ha _ hm
    exact ⟨j, hj.trans (hs.pull he).symm⟩)
  have hh := hk r d hw (fun x => (hy x).trans (heq x))
  rw [knuthK, knuthDelta, hlen] at hh
  split at hh
  next h => exact ⟨by omega, fun _ => hcrit h⟩
  exact ⟨by omega, by intro; omega⟩

theorem four_independent (hi : Inst37 σ) (hf : σ.Fp.length = 4) (hm : σ.Re.length = 4) :
    Lower σ ∧ Sharp σ := by
  have hc := inst11_of_inst37 hi
  have hp : phi11 σ = 16 := by rw [phi11, hi.noAux, hf, hm]; rfl
  have bound (n) (hn : Fit σ n) : 10 ≤ n.price ∧ (n.price ≤ 10 → Balanced σ) := by
    obtain ⟨m, ho, hb, hv⟩ := hn.best (nonconstant hi (by omega))
    obtain ⟨a, ha⟩ := ho.src.reads
    have := (ho.toOpt.fit hc).two_inputs hi (by omega)
    have := (ha.span ho.run hi (by omega) (.inl (by omega))).length
    by_cases h : 10 < n.price
    · exact ⟨by omega, by intro; omega⟩
    have he := ho.run.surplus hb
    have hh := ho.toOpt.cube_bound hb hi (by omega) (by omega) (by omega) (hf.symm ▸ kLower_four)
    change m.gates + m.X.length ≤ n.price at hv
    exact ⟨by omega, fun _ => hh.2 (by omega)⟩
  constructor
  · intro n hn
    have := (bound n hn).1
    exact .inl (by omega)
  intro _ _ hu n hn
  have : ¬n.price ≤ 10 := fun he => hu ((bound n hn).2 he)
  omega

#print axioms four_independent

end KnuthNet
