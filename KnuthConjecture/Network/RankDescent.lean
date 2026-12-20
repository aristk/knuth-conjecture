import KnuthConjecture.Network.Kernel

set_option autoImplicit false

/-! # Rank at equality and the removal of auxiliary names -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {i j p : Nat} {z : Bits}

/-- Fixing a freely flippable auxiliary does not merge any surviving names. -/
theorem real_after_free (h : Inst11 σ) (hi : i ∈ σ.S) (hr : i ∉ σ.Re)
    (ho : σ.dir p i = true) (hz : Shift σ z) (hu : z i = true)
    (hf : ∀ t ∈ σ.S, t ≠ i → z t = false) (b : Bool) (hj : j ∈ σ.Re) :
    j ∈ (cut11 σ (input11 i) p b).Re := by
  let P := sect145 σ (input11 i) p b
  have hjS := h.pre.realSub j hj
  have hji : j ≠ i := fun e => hr (e ▸ hj)
  have hn : zeroCol145 P.Fp P.dir j = false :=
    Bool.eq_false_iff.mpr fun he => hji ((primary_zero h hi ho hjS).mp he)
  have rep (t) (ht : t ∈ σ.Re) : rep145 P t = t := by
    obtain ⟨hk, he⟩ := rep_colEq145 P (h.pre.realSub t ht)
    symm
    apply Classical.byContradiction
    intro hne
    have hti : t ≠ i := fun e => hr (e ▸ ht)
    have hki : rep145 P t ≠ i := by
      intro e
      apply hti
      apply (primary_zero h hi ho (h.pre.realSub _ ht)).mp
      change zeroCol145 P.Fp P.dir t = true
      rw [zeroCol_congr145 _ _ he, e]
      exact cut_zero11 ho
    have hd := section_pair_distinct145 h.distinct (h.pre.realSub t ht) hk hne he
    have hv := lift_vanishing ho (boolLinear_pair114 t (rep145 P t)) (fun q hq => by
      change xor (P.dir q t) (P.dir q (rep145 P t)) = false
      rw [(colEq_true145 _ _ _ _).mp he q hq, Bool.xor_self])
    have heq : xor (z t) (z (rep145 P t)) = z i := by
      apply on_direction (σ := σ) hz
      intro q hq
      simpa [show xor (σ.dir p t) (σ.dir p (rep145 P t)) = true from bne_iff_ne.mpr hd] using hv q hq
    simp [hf t (h.pre.realSub t ht) hti, hf _ hk hki, hu] at heq
  have hm : mem145 P j = [j] := by
    apply filter_single37 _ _ j h.pre.Renodup hj (by simp [hn, rep j hj])
    intro k hk hkj
    simp [rep k hk, hkj]
  refine List.mem_filter.mpr ⟨(mem_reps145 P j).mpr
    ⟨(mem_nz145 P j).mpr ⟨hjS, hn⟩, rep j hj⟩, decide_eq_true ?_⟩
  change mcoef145 P j % 3 ≠ 0
  simpa [mcoef145, hm] using gam_ne145 P j

end KnuthChart

namespace KnuthNet

open KnuthChart KnuthMatrix

def FullRank (σ : State145) : Prop :=
  ∀ n : Net, Fit σ n → 16 ≤ phi11 σ → phi11 σ = (n.price : Int) + 6 → Separates σ.Dom n

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {z : Bits}

theorem Below.real_reads (ih : Below Lower σ) (h : Fit τ n) (ha : Reads τ n a)
    (hp : 14 < phi11 τ) (hd : τ.Fp.length < σ.Fp.length)
    (he : phi11 τ = (n.price : Int) + 6) (q) (hq : q ∈ n.X) : a q ∈ τ.Re := by
  apply Classical.byContradiction
  intro hn
  exact (ih.zero_group h hp hd he (ha q hq).1 hn).1 q hq (ha q hq).2

/-- At equality an invisible shift can move auxiliary groups only.
    Fix each free auxiliary after adjusting the shift to preserve the cut. -/
theorem Below.real_rank {τ : State145} {z : Bits} (ih : Below Lower σ) (ir : Below FullRank σ)
    (h : Fit τ n) (ha : Reads τ n a) (hp : 16 ≤ phi11 τ) (hd : τ.Fp.length < σ.Fp.length)
    (he : phi11 τ = (n.price : Int) + 6) (hz : Invisible τ n a z) :
    ∀ j ∈ τ.Re, z j = false := by
  by_cases hs : ∀ i ∈ τ.S, i ∈ τ.Re
  · have h0 : aux145 τ = 0 := Nat.sub_eq_zero_of_le
      (nodup_length_le145 _ _ h.inst.pre.Snodup hs)
    have hi := inst37_of_inst11 h.inst (h.inst.accepts (by omega)) h0
    exact fun j _ => congrFun (ha.invisible_iff.mp (ir τ hi hd n h hp he) _ hz) j
  obtain ⟨i, hi, hr, _⟩ := preferred_aux hs
  obtain ⟨_, u, hu, ht, hf⟩ := ih.zero_group h (by omega) hd he hi hr
  have fixed (k) (hk : k ∈ τ.Re) := hf k (h.inst.pre.realSub k hk) (fun e => hr (e ▸ hk))
  obtain ⟨p, hp', ho⟩ := h.inst.nonzero i hi
  obtain ⟨b, hl, _⟩ := aux_phase h.inst (h.inst.accepts (by omega)) (by omega) hi hr hp' ho
  let ρ := cut11 τ (input11 i) p b
  have linear := coordinateEvaluation_boolLinear i
  have hs : Sub τ ρ := X11.netCutSub h.inst linear hp' ho b
  have hd' : ρ.Fp.length + 1 = τ.Fp.length := cut_dim11 _ hp' b
  have hρ := h.sub hs
  have hv := ih.large hρ (by change phi11 τ ≤ phi11 ρ at hl; omega) (by omega)
  change phi11 τ ≤ phi11 ρ at hl
  have real (k) (hk : k ∈ τ.Re) : k ∈ ρ.Re := real_after_free h.inst hi hr ho hu ht hf b hk
  have hr' (q) (hq : q ∈ n.X) := ih.real_reads h ha (by omega) hd he q hq
  have ha' : Reads ρ n a := fun q hq =>
    ⟨hρ.inst.pre.realSub _ (real _ (hr' q hq)), (ha q hq).2.restrict hs.dom⟩
  obtain ⟨w, hw, hw0, hw'⟩ : ∃ w, Shift τ w ∧ w i = false ∧ ∀ k ∈ τ.Re, w k = z k := by
    cases e : z i
    · exact ⟨z, hz.shift, e, fun _ _ => rfl⟩
    exact ⟨xorDir z u, hz.shift.add hu, by simp [xorDir, e, ht],
      fun k hk => by simp [xorDir, fixed k hk]⟩
  have hwi : Invisible ρ n a w :=
    ⟨hw.restrict h.inst linear hp' ho b hw0, fun q hq => (hw' _ (hr' q hq)).trans (hz.read q hq)⟩
  have hh := ih.real_rank ir hρ ha' (by omega) (by omega) (by omega) hwi
  exact fun j hj => (hw' j hj).symm.trans (hh j (real j hj))
termination_by τ.Fp.length
decreasing_by exact Nat.le_of_eq hd'

#print axioms Below.real_rank

/-- The equality problem reduced to a normalized optimum. -/
structure Equality (σ : State145) (n : Net) (a : Nat → Nat) : Prop where
  inst : Inst37 σ
  large : 16 ≤ phi11 σ
  price : phi11 σ = (n.price : Int) + 6
  opt : Opt σ.Dom (target σ) (Input σ) n
  basic : Basic n
  reads : Reads σ n a
  lowerIH : Below Lower σ
  rankIH : Below FullRank σ

theorem Equality.fit (h : Equality σ n a) : Fit σ n := h.opt.fit (inst11_of_inst37 h.inst)

theorem Equality.budget (h : Equality σ n a) : 2 * (n.X.length : Int) + 6 ≤ phi11 σ := by
  have := h.opt.run.surplus h.basic
  have hp := h.price
  have he := h.inst.noAux
  unfold phi11 at *
  omega

theorem fullRank_of_basic (hi : Inst37 σ) (hl : Lower σ)
    (ih : Below Lower σ) (ir : Below FullRank σ)
    (step : ∀ n a, Equality σ n a → Separates σ.Dom n) : FullRank σ := by
  intro n h hp he
  have ho := nonconstant hi (by omega)
  have hn := h.opt_of_low ho (fun t ht => by
    rcases hl _ ht with hb | ⟨e, _⟩
    · omega
    have := e.phi hi
    omega)
  let A := fun f => ∃ k ∈ n.X, f = n.port k
  have hs : Sources σ.Dom A n := ⟨fun i hi => ⟨_, ⟨i, hi, rfl⟩, Same.refl _ _⟩⟩
  obtain ⟨m, hm⟩ := best_exists h.run hs
  have ha : Sources σ.Dom (Input σ) m := by
    constructor
    intro i hi
    obtain ⟨_, ⟨k, hk, rfl⟩, hf⟩ := hm.src.input i hi
    obtain ⟨g, hg, he⟩ := hn.src.input k hk
    exact ⟨_, hg, hf.trans he⟩
  have h1 := hm.low n h.run hs
  have h2 := hn.low m hm.run ha
  have hm' : Opt σ.Dom (target σ) (Input σ) m :=
    ⟨hm.run, ha, fun t ht hu => Nat.le_trans h1 (hn.low t ht hu)⟩
  obtain ⟨a, ha'⟩ := ha.reads
  intro x hx y hy he'
  apply step m a ⟨hi, hp, by omega, hm', hm.basic ho, ha', ih, ir⟩ x hx y hy
  intro q hq
  obtain ⟨_, ⟨k, hk, rfl⟩, hf⟩ := hm.src.input q hq
  exact hf.agree hx hy (he' k hk)

#print axioms fullRank_of_basic

end KnuthNet
