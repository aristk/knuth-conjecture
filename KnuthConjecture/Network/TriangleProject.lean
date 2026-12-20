import KnuthConjecture.Network.SharedThird

set_option autoImplicit false

/-! # Projecting one triangle with two read names -/

namespace KnuthChart

open KnuthMatrix KnuthNet

/-- None of the three names lies in another triangle. -/
structure SeparateTriangle (σ : State145) (i j k : Nat) : Prop where
  real : i ∈ σ.Re
  pair : PairAt σ (input11 i) j k
  first : ∀ u v, PairAt σ (input11 i) u v → u = j ∨ u = k
  second : ∀ u v, PairAt σ (input11 j) u v → u = i ∨ u = k
  third : ∀ u v, PairAt σ (input11 k) u v → u = i ∨ u = j

variable {σ : State145} {i j k p u v r : Nat} {b : Bool}

namespace SeparateTriangle

theorem swap (h : SeparateTriangle σ i j k) : SeparateTriangle σ j i k :=
  ⟨h.pair.left, h.pair.turn h.real, h.second, h.first, fun u v h' => (h.third u v h').symm⟩

theorem reverse (h : SeparateTriangle σ i j k) : SeparateTriangle σ i k j :=
  ⟨h.real, h.pair.swap, fun u v h' => (h.first u v h').symm, h.third, h.second⟩

theorem singleton (h : SeparateTriangle σ i j k) (hi : Inst37 σ) (ho : σ.dir p i = true)
    (hu : u ∈ σ.Re) (hj : u ≠ j) (hk : u ≠ k) (hv : v ∈ σ.Re)
    (hc : colEq145 (σ.Fp.erase p) (pivotDirection (input11 i) σ.dir p) u v = true) :
    u = v := by
  apply Classical.byContradiction
  intro hn
  exact (h.first u v (PairAt.of_col hi ho hu hv hn hc)).elim hj hk

theorem stays (h : SeparateTriangle σ i j k) (hi : Inst37 σ) (ho : σ.dir p i = true)
    (hu : u ∈ σ.Re) (he : u ≠ i) (hj : u ≠ j) (hk : u ≠ k)
    (hc : Inst37 (cut11 σ (input11 i) p b)) : u ∈ (cut11 σ (input11 i) p b).Re := by
  let P := sect145 σ (input11 i) p b
  have hs := hi.normal.realSub u hu
  obtain ⟨hm, hv⟩ := rep_colEq145 P hs
  have eq := h.singleton hi ho hu hj hk (real_of_mem hi hm) hv
  exact real_of_mem hc ((mem_reps145 P u).mpr ⟨(mem_nz145 P u).mpr ⟨hs,
    Bool.eq_false_iff.mpr (fun e => he ((primary_zero (inst11_of_inst37 hi)
      (hi.normal.realSub _ h.real) ho hs).mp e))⟩, eq.symm⟩)

/-- A triangle involving a merged name in the projection would
    already meet the original triangle before projection. -/
theorem not_merged (h : SeparateTriangle σ i j k)
    (ho : σ.dir p i = true)
    (hu : u ∈ σ.Re) (he : u ≠ i) (hj : u ≠ j) (hk : u ≠ k) (hv : v ∈ σ.Re)
    (hm : PairAt (cut11 σ (input11 i) p b) (input11 u) j v) : False := by
  let l := fun z : Bits => xor (xor (z j) (z v)) (z u)
  have hl : BoolLinearForm l := linear_xor (boolLinear_pair114 j v) (coordinateEvaluation_boolLinear u)
  have heq := lift_vanishing (p := p) ho hl (by
    intro q hq
    have := hm.sum q hq
    change xor (xor _ _) _ = false
    rw [show xor (pivotDirection (input11 i) σ.dir p q j)
        (pivotDirection (input11 i) σ.dir p q v) =
        pivotDirection (input11 i) σ.dir p q u from this, Bool.xor_self])
  cases e : l (σ.dir p)
  · apply (not_or.mpr ⟨he, hk⟩ : ¬ (u = i ∨ u = k))
    apply h.second u v
    refine ⟨hu, hv, fun t ht => ?_⟩
    have hh := heq t ht
    rw [e, Bool.and_false] at hh
    have hf : xor (σ.dir t j) (σ.dir t v) = σ.dir t u := bxor_false145 hh
    simp [input11, ← hf]
  apply (not_or.mpr ⟨he, hj⟩ : ¬ (u = i ∨ u = j))
  apply h.third u v
  refine ⟨hu, hv, fun t ht => ?_⟩
  have hh := heq t ht
  rw [e, Bool.and_true, ← show xor (σ.dir t j) (σ.dir t k) = σ.dir t i from h.pair.sum t ht] at hh
  change xor (σ.dir t u) (σ.dir t v) = σ.dir t k
  unfold l at hh
  rw [Bool.xor_assoc] at hh
  have := Bool.xor_right_inj.mp hh
  exact (Bool.xor_comm _ _).trans this

end SeparateTriangle
end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {b : Bool} {i j k q p : Nat}

/-- Normalize the rows without changing the primary names or their
    values. The optimal price cannot drop. -/
theorem Opt.basic_same {D : Domain} {s : Sig} {A : Sig → Prop}
    (ho : Opt D s A n) (hv : ¬Fixed D s) :
    ∃ m, Opt D s A m ∧ Basic m ∧ m.price = n.price ∧ m.X = n.X ∧ m.v = n.v := by
  let P (t : Net) := Runs D s t ∧ t.X = n.X ∧ t.v = n.v ∧ t.price ≤ n.price
  obtain ⟨m, ⟨hr, hx, hw, hp⟩, hmin⟩ :=
    minimize P (fun t => size t.R) n ⟨ho.run, rfl, rfl, Nat.le_refl _⟩
  have ha := ho.src.inherit hw (fun i hi => hx ▸ hi)
  have he := Nat.le_antisymm hp (ho.low _ hr ha)
  have hm : Opt D s A m := ⟨hr, ha, fun t ht hu => he.symm ▸ ho.low t ht hu⟩
  exact ⟨m, hm, hm.basic_of_rows hv (fun t ht hx' hw' hp' _ =>
    hmin _ ⟨ht, hx'.trans hx, hw'.trans hw, Nat.le_trans hp' hp⟩), he, hx, hw⟩

namespace Equality

theorem separate (h : Equality σ n a) (hq : 18 ≤ phi11 σ)
    (hroom : 20 ≤ phi11 σ ∨ n.X.length = σ.Fp.length)
    (hi : i ∈ n.X.map a) (hj : j ∈ n.X.map a) (hm : PairAt σ (input11 i) j k) :
    k ∉ n.X.map a ∧ SeparateTriangle σ i j k := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hj
  obtain ⟨_, g⟩ := h.reads.primary h.inst h.opt h.basic hr
  obtain ⟨_, g'⟩ := h.reads.primary h.inst h.opt h.basic hs
  obtain ⟨_, _, h1, h2⟩ := h.one_pair g hq hroom hm
  obtain ⟨_, _, h3, _⟩ := h.one_pair g' hq hroom (hm.turn g.real)
  have hk := (h2.resolve_right (fun h => h.2 hj)).2
  exact ⟨hk, g.real, hm, h1, h3, fun _ _ =>
    h.third hq hroom hm.right hk hi hj (hm.swap.turn g.real)⟩

/-- After a cheap restriction, the representative of each surviving
    primary is a read of a smaller normalized equality. -/
theorem descend (h : Equality σ n a) (hq : 18 ≤ phi11 σ)
    (g : Primary σ n q (a q) p) (e : LightSection σ n q (a q) p b) :
    let τ := cut11 σ (input11 (a q)) p b
    let d := rep145 (sect145 σ (input11 (a q)) p b) ∘ a
    ∃ m, Equality τ m d ∧ m.X = n.X.erase q := by
  intro τ d
  let P := sect145 σ (input11 (a q)) p b
  have hd : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 _ g.pivot b)
  have hc : phi11 σ - phi11 τ = 2 := e.cost
  have hv := nonconstant e.clean (by change 0 < phi11 τ; omega)
  obtain ⟨t, f, ht, ho, hr, hx, he, _⟩ := e.program
  obtain ⟨m, hm, hb, hprice, hx', hw⟩ := ho.basic_same hv
  have hi := inst11_of_inst37 h.inst
  have sub : Sub σ τ := X11.netCutSub hi (coordinateEvaluation_boolLinear _) g.pivot g.odd b
  have hr' : Reads τ m d := by
    intro i hi'
    have hmem := hr.inputs i (hx' ▸ hi')
    have hs := (h.reads _ hmem).1
    have hz : zeroCol145 P.Fp P.dir (a i) = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      have hh := (primary_zero hi (h.inst.normal.realSub _ g.real) g.odd hs).mp he
      have eq := h.opt.distinct (nonconstant h.inst (by omega)) i hmem q g.input
        ((h.reads _ hmem).2.trans (by rw [hh]; exact g.same.symm))
      rw [hx', hx] at hi'
      exact ((h.opt.run.lin.inputs.mem_erase_iff.mp hi').1 eq)
    refine ⟨rep_mem_reps145 P ((mem_nz145 P (a i)).mpr ⟨hs, hz⟩), ?_⟩
    rw [Net.port, hw, hr.val]
    exact ((h.reads i hmem).2.restrict sub.dom).trans
      (same_of_col sub.inst (rep_colEq145 P hs).2)
  change phi11 τ = (t.price : Int) + 6 at he
  exact ⟨m, ⟨e.clean, by omega, by omega, hm, hb, hr', fun _ hi hl =>
    h.lowerIH _ hi (Nat.lt_trans hl hd), fun _ hi hl => h.rankIH _ hi (Nat.lt_trans hl hd)⟩,
    hx'.trans hx⟩

#print axioms separate
#print axioms descend

end Equality
end KnuthNet
