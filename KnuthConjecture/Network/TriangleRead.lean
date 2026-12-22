import KnuthConjecture.Network.PrimaryPairs

set_option autoImplicit false

/-! # The unique triangle at a read name -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i j k p : Nat}

theorem PairAt.primary_ne (h : PairAt σ (input11 i) j k) (hi : Inst37 σ) : j ≠ i := by
  intro he
  obtain ⟨t, ht, hu⟩ := hi.normal.nonzero k (hi.normal.realSub _ h.right)
  have := h.sum t ht
  simp [input11, he, hu] at this

theorem PairAt.turn (h : PairAt σ (input11 i) j k) (hi : i ∈ σ.Re) :
    PairAt σ (input11 j) i k := by
  refine ⟨hi, h.right, fun t ht => ?_⟩
  have he : xor (σ.dir t j) (σ.dir t k) = σ.dir t i := h.sum t ht
  simp [input11, ← he]

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {b : Bool} {q i j p k : Nat}

/-- The smaller equality obtained by fixing a private input.
    The rebuilt program has exactly the remaining primary names. -/
structure LightSection (σ : State145) (n : Net) (q i p : Nat) (b : Bool) : Prop where
  clean : Inst37 (cut11 σ (input11 i) p b)
  cost : cost11 σ (input11 i) p b = 2
  once : n.d q = 1
  program : let τ := cut11 σ (input11 i) p b
    ∃ m f, Fit τ m ∧ Opt τ.Dom (target τ) (Input τ) m ∧ Rebuilt τ.Dom (target τ) n m f ∧
      m.X = n.X.erase q ∧ phi11 τ = (m.price : Int) + 6 ∧ bonus f n.G n.o = 0

namespace Equality

theorem light (h : Equality σ n a) (g : Primary σ n q (a q) p)
    (hq : 18 ≤ phi11 σ) (hc : cost11 σ (input11 (a q)) p b ≤ 2) :
    LightSection σ n q (a q) p b := by
  let τ := cut11 σ (input11 (a q)) p b
  have sub : Sub σ τ := X11.netCutSub h.fit.inst (coordinateEvaluation_boolLinear _) g.pivot g.odd b
  have hd : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 _ g.pivot b)
  change phi11 σ - phi11 τ ≤ 2 at hc
  have clean := h.cheap_clean (h.fit.sub sub) hd (h.applies sub) (by omega) (by omega) (g.clash b)
  have hi := inst37_of_inst11 sub.inst (sub.inst.accepts (by omega))
    (Nat.sub_eq_zero_of_le (nodup_length_le145 _ _ sub.inst.pre.Snodup clean))
  obtain ⟨m, f, hm, hr, hx, hv⟩ := g.restrict b (by change 10 < phi11 τ; omega)
  have := h.price
  have : 1 ≤ n.d q := List.count_pos_iff.mpr (h.basic.used _ g.input)
  obtain ⟨he, ho⟩ := h.paid (τ := τ) hm (by omega) hd (by omega)
  exact ⟨hi, by change phi11 σ - phi11 τ = 2; omega, by omega, m, f, hm, ho, hr, hx, he, by omega⟩

/-- There is at most one pair which cancels on the expensive side.
    On the other side the cost is exactly two. -/
theorem one_cancel (h : Equality σ n a) (g : Primary σ n q (a q) p)
    (hq : 18 ≤ phi11 σ) (hroom : 20 ≤ phi11 σ ∨ n.X.length = σ.Fp.length)
    (hz : k ∈ pairZ145 (sect145 σ (input11 (a q)) p b)) :
    pairZ145 (sect145 σ (input11 (a q)) p b) = [k] ∧
      LightSection σ n q (a q) p (!b) := by
  let l := input11 (a q)
  let Z := pairZ145 (sect145 σ l p b)
  have hz' := h.one_phase g hq hroom hz
  have he := cost_exact11 h.fit.inst l g.pivot (!b)
  have hs := pairZ_swap_distinct145 h.fit.inst.pre h.fit.inst.distinct l g.pivot (!b)
  rw [Bool.not_not] at hs
  dsimp only at he
  rw [← hs, hz', List.length_nil] at he
  have hl : 0 < (pairZ145 (sect145 σ l p b)).length := List.length_pos_of_mem hz
  have hh : 0 < hOne145 (sect145 σ l p (!b)) :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨g.real, cut_zero11 g.odd⟩)
  have ht := h.light g hq (b := !b) (by change cost11 σ l p (!b) ≤ 2; omega)
  have hc : cost11 σ l p (!b) = 2 := ht.cost
  have len : Z.length = 1 := by unfold Z; omega
  obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp len
  change k ∈ Z at hz
  rw [hr, List.mem_singleton] at hz
  exact ⟨by rw [hz]; exact hr, ht⟩

theorem one_pair (h : Equality σ n a) (g : Primary σ n q (a q) p)
    (hq : 18 ≤ phi11 σ) (hroom : 20 ≤ phi11 σ ∨ n.X.length = σ.Fp.length)
    (hm : PairAt σ (input11 (a q)) i j) :
    ∃ b, LightSection σ n q (a q) p b ∧
      (∀ u v, PairAt σ (input11 (a q)) u v → u = i ∨ u = j) ∧
      ((i ∈ n.X.map a ∧ j ∉ n.X.map a) ∨ (j ∈ n.X.map a ∧ i ∉ n.X.map a)) := by
  let l := input11 (a q)
  have hl : BoolLinearForm l := coordinateEvaluation_boolLinear _
  obtain ⟨b, _, _, hz, _⟩ := cancelling_phase h.inst g.pivot hm.left hm.right
    (hm.ne g.pivot g.odd) (hm.survives h.inst g.pivot g.odd) (hm.equal g.pivot g.odd)
  obtain ⟨he, sec⟩ := h.one_cancel g hq hroom hz
  refine ⟨!b, sec, ?_, ?_⟩
  · intro u v huv
    have hu : rep145 (sect145 σ (input11 (a q)) p b) u ∈
        pairZ145 (sect145 σ (input11 (a q)) p b) := by
      apply Classical.byContradiction
      intro hn
      have hh := (huv.other h.inst g.pivot g.odd (b := b)).mpr hn
      rw [h.one_phase g hq hroom hz] at hh
      contradiction
    rw [he, List.mem_singleton] at hu
    change rep145 (sect145 σ (input11 (a q)) p b) u =
      rep145 (sect145 σ (input11 (a q)) p b) i at hu
    apply (hm.members h.inst g.pivot g.odd b).2.2.2.1
    rw [← hu]
    exact (mem_cls145 _ _ _).mpr ⟨h.inst.normal.realSub _ huv.left,
      colEq_symm145 (rep_colEq145 (sect145 σ l p b) (h.inst.normal.realSub _ huv.left)).2⟩
  have yes : i ∈ n.X.map a ∨ j ∈ n.X.map a := by
    let τ := cut11 σ l p b
    have sub : Sub σ τ := X11.netCutSub h.fit.inst hl g.pivot g.odd b
    have hc := cost_input11 h.fit.inst (h.inst.normal.realSub _ g.real) g.pivot g.odd b
    rw [ite_eq_left g.real, sec.cost] at hc
    change phi11 σ - phi11 τ + 2 ≤ 8 at hc
    have hd : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 _ g.pivot b)
    obtain ⟨hk, hnr⟩ := (mem_cancel_iff h.inst g.pivot).mp hz
    have hh : ∃ t ∈ n.X, Same τ.Dom (n.port t) (coord (rep145 (sect145 σ l p b) i)) := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨ρ, hr, hr', _, _, hd', _, hp'⟩ := h.refund sub hk hnr
        (fun t ht he => hn ⟨t, ht, he⟩)
      have := h.price
      have hv := (h.paid hr (by omega) (by omega) (by omega)).2.inputs
        (varies_large hr.inst (by omega))
      rw [hd'] at hv
      exact g.clash _ hv
    obtain ⟨t, ht, hcol⟩ := h.col_read hl g.pivot g.odd hh
    have hmem := (hm.members h.inst g.pivot g.odd b).2.2.2.1 t
      ((mem_cls145 _ _ _).mpr ⟨h.inst.normal.realSub _ (h.read_real ht), colEq_symm145 hcol⟩)
    rcases hmem with rfl | rfl
    · exact .inl ht
    · exact .inr ht
  have no (hi : i ∈ n.X.map a) (hj : j ∈ n.X.map a) : False := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
    have hu' := (List.mem_erase_of_ne (show u ≠ q from fun e =>
      hm.primary_ne h.inst (congrArg a e))).mpr hu
    have hv' := (List.mem_erase_of_ne (show v ≠ q from fun e =>
      hm.swap.primary_ne h.inst (congrArg a e))).mpr hv
    have sub := X11.netCutSub h.fit.inst hl g.pivot g.odd (!b)
    obtain ⟨m, f, _, ho, hr, hx, _, _⟩ := sec.program
    have hd := ho.inputs (nonconstant sec.clean (by
      have hc := sec.cost; unfold cost11 at hc; omega))
    rw [hr.val, hx] at hd
    have hs := same_of_col sub.inst (hm.equal g.pivot g.odd)
    have h' := hd.unique _ hu' _ hv' (((h.reads _ hu).2.restrict sub.dom).trans
      (hs.trans ((h.reads _ hv).2.restrict sub.dom).symm))
    exact hm.ne g.pivot g.odd (congrArg a h')
  exact yes.imp (fun hi => ⟨hi, no hi⟩) (fun hj => ⟨hj, fun hi => no hi hj⟩)

#print axioms one_pair

end Equality
end KnuthNet
