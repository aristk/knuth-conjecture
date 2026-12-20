import KnuthConjecture.LowerBound.Net

set_option autoImplicit false
namespace X11

theorem netCutSub {σ : State145} (hi : Inst11 σ) {l : S} (hl : BoolLinearForm l)
    {p : Nat} (hp : p ∈ σ.Fp) (ho : l (σ.dir p) = true) (e : Bool) :
    Sub σ (cut11 σ l p e) := by
  let P := sect145 σ l p e
  have hP : P.Pre := sect145_pre hi.pre l hp e
  have hd (v) (hv : P.Dom v) := ((cut_dom11 hi hl hp ho e v).mp hv).1
  refine ⟨cut_inst11 hi l hp e, hd, fun _ hv => output_clean145 hP hv, ?_,
    .inr (Nat.le_of_eq (cut_dim11 l hp e))⟩
  intro x hx
  rcases hx with ⟨b, hb⟩ | ⟨i, hiS, b, hb⟩
  · exact .inl ⟨b, fun v hv => hb v (hd v hv)⟩
  by_cases hz : zeroCol145 P.Fp P.dir i = true
  · refine .inl ⟨xor (P.x0 i) b, fun v hv => ?_⟩
    rw [hb v (hd v hv), input11, dom_zeroCol145 hP.chart hv hz]
  · have hr := rep_mem_reps145 P ((mem_nz145 P i).mpr ⟨hiS, Bool.eq_false_iff.mpr hz⟩)
    refine .inr ⟨rep145 P i, hr, xor (kappa145 P i) b, fun v hv => ?_⟩
    rw [hb v (hd v hv), input11, dom_colEq145 hP.chart hv (rep_colEq145 P hiS).2,
      Bool.xor_assoc]
    rfl

theorem atomFix {σ : State145} (hi : Inst11 σ) {x : S} (hx : Atom σ x) :
    ∃ τ, Sub σ τ ∧ Fixed τ x ∧ phi11 σ - phi11 τ ≤ 4 := by
  rcases hx with hf | ⟨i, hiS, a, ha⟩
  · exact ⟨σ, ⟨hi, fun _ h => h, fun _ _ => rfl, fun _ h => h, .inl rfl⟩, hf, by omega⟩
  obtain ⟨p, hp, ho⟩ := hi.nonzero i hiS
  have hc := cost_input11 hi hiS hp ho false
  obtain ⟨e, he⟩ : ∃ e, cost11 σ (input11 i) p e ≤ 4 := by
    by_cases h : cost11 σ (input11 i) p false ≤ 4
    · exact ⟨false, h⟩
    · exact ⟨!false, by split at hc <;> omega⟩
  have hl : BoolLinearForm (input11 i) := coordinateEvaluation_boolLinear i
  refine ⟨_, netCutSub hi hl hp ho e, ⟨xor e a, fun v hv => ?_⟩, he⟩
  obtain ⟨hd, h⟩ := (cut_dom11 hi hl hp ho e v).mp hv
  rw [ha v hd, h]

theorem pairFix {σ : State145} (hi : Inst11 σ) {x y z : S} (hx : Atom σ x) (hy : Atom σ y)
    (hs : Sum σ x y z) :
    ∃ τ, Sub σ τ ∧ Fixed τ z ∧ (phi11 σ - phi11 τ ≤ 4 ∨
      (phi11 σ - phi11 τ ≤ 6 ∧ Fixed τ x ∧ Fixed τ y)) := by
  have refl : Sub σ σ := ⟨hi, fun _ h => h, fun _ _ => rfl, fun _ h => h, .inl rfl⟩
  have comp {ρ τ} (h : Sub σ ρ) (g : Sub ρ τ) : Sub σ τ := by
    refine ⟨g.inst, fun v hv => h.dom v (g.dom v hv),
      fun v hv => (g.target v hv).trans (h.target v (g.dom v hv)),
      fun u hu => g.atoms u (h.atoms u hu), ?_⟩
    rcases g.dim with rfl | hg
    · exact h.dim
    rcases h.dim with rfl | hh
    · exact .inr hg
    · exact .inr (Nat.lt_trans hg hh)
  have free {ρ : State145} (h : Inst11 ρ) {k : Nat} (hk : k ∈ ρ.S) (hn : k ∉ ρ.Re) :
      ∃ τ, Sub ρ τ ∧ Fixed τ (input11 k) ∧ phi11 ρ - phi11 τ ≤ 0 := by
    obtain ⟨p, hp, ho, e, he⟩ := fix_aux11 h hk hn
    have hl : BoolLinearForm (input11 k) := coordinateEvaluation_boolLinear k
    exact ⟨_, netCutSub h hl hp ho e, ⟨e, fun v hv => ((cut_dom11 h hl hp ho e v).mp hv).2⟩, he⟩
  obtain ⟨c, hc⟩ := hs
  change ∀ v, σ.Dom v → z v = xor (xor (x v) (y v)) c at hc
  have both {τ} (h : Sub σ τ) (fx : Fixed τ x) (fy : Fixed τ y) : Fixed τ z := by
    obtain ⟨a, ha⟩ := fx
    obtain ⟨b, hb⟩ := fy
    refine ⟨xor (xor a b) c, fun v hv => ?_⟩
    rw [hc v (h.dom v hv), ha v hv, hb v hv]
  by_cases cheap : ∃ τ, Sub σ τ ∧ Fixed τ z ∧ phi11 σ - phi11 τ ≤ 4
  · obtain ⟨τ, ht, hz, he⟩ := cheap
    exact ⟨τ, ht, hz, .inl he⟩
  -- If one operand is free, fix the other atom on the resulting domain.
  have real {u v : S} (hu : Atom σ u) (hv : Atom σ v)
      (sum : ∀ {τ}, Sub σ τ → Fixed τ u → Fixed τ v → Fixed τ z) :
      ∃ i ∈ σ.Re, Same σ u (input11 i) := by
    have paid {ρ} (h : Sub σ ρ) (fu : Fixed ρ u) (he : phi11 σ - phi11 ρ ≤ 0) : False := by
      obtain ⟨τ, ht, fv, hcost⟩ := atomFix h.inst (h.atoms v hv)
      obtain ⟨a, ha⟩ := fu
      have hs' := comp h ht
      exact cheap ⟨τ, hs', sum hs' ⟨a, fun w hw => ha w (ht.dom w hw)⟩ fv, by omega⟩
    rcases hu with hf | ⟨i, hiS, a, ha⟩
    · exact (paid refl hf (by omega)).elim
    by_cases hiR : i ∈ σ.Re
    · exact ⟨i, hiR, a, ha⟩
    obtain ⟨ρ, h, ⟨b, hb⟩, he⟩ := free hi hiS hiR
    exact (paid h ⟨xor b a, fun w hw => by rw [ha w (h.dom w hw), hb w hw]⟩ he).elim
  obtain ⟨i, hiR, a, ha⟩ := real hx hy both
  obtain ⟨j, hjR, b, hb⟩ := real hy hx (fun h fy fx => both h fx fy)
  have phase (v) (hv : σ.Dom v) :
      z v = xor (xor11 i j v) (xor (xor a b) c) := by
    rw [hc v hv, ha v hv, hb v hv]
    simp only [input11, xor11, Bool.xor_assoc, Bool.xor_left_comm]
  have hij : i ≠ j := by
    intro heq
    apply cheap
    refine ⟨σ, refl, ⟨xor (xor a b) c, fun v hv => ?_⟩, by omega⟩
    rw [phase v hv, xor11, heq, Bool.xor_self, Bool.false_xor]
  have hiS := hi.pre.realSub i hiR
  have hjS := hi.pre.realSub j hjR
  obtain ⟨p, hp, hne⟩ := hi.distinct i hiS j hjS hij
  have hl : BoolLinearForm (xor11 i j) := by
    refine ⟨rfl, fun u v => ?_⟩
    simp only [xor11, xorDir, Bool.xor_assoc, Bool.xor_left_comm]
  have ho : xor11 i j (σ.dir p) = true := bne_iff_ne.mpr hne
  have high (e) : 4 < cost11 σ (xor11 i j) p e := by
    apply Int.lt_of_not_ge
    intro he
    apply cheap
    refine ⟨_, netCutSub hi hl hp ho e, ⟨xor e (xor (xor a b) c), fun v hv => ?_⟩, he⟩
    obtain ⟨hd, hv'⟩ := (cut_dom11 hi hl hp ho e v).mp hv
    rw [phase v hd, hv']
  -- Take the cancelling half and fix its merged representative for free.
  obtain ⟨e, he, he', hrj, hr, _⟩ := case5_cost11 hi hiR hjR hij hp hne high
  have hOne : hOne145 (sc11 σ i j p e) = 0 := by
    have h := cost_pair11 hi (xor11 i j) hp e
    dsimp only at h
    unfold sc11
    omega
  obtain ⟨hk, _, hlen⟩ := pair_data11 hi hiR hjR hij hp hne e hOne
  have hzero := (phase_swap_distinct145 hi.pre hi.distinct hp e hk hlen).mpr
    (of_decide_eq_true (List.mem_filter.mp hr).2)
  let P := sc11 σ i j p (!e)
  let ρ := clean145 P
  let k := rep145 P i
  have h : Sub σ ρ := netCutSub hi hl hp ho (!e)
  have hn : k ∉ ρ.Re := fun hm => (of_decide_eq_true (List.mem_filter.mp hm).2) hzero
  obtain ⟨τ, ht, ⟨d, hd⟩, hcost⟩ := free h.inst (show k ∈ ρ.S from hk) hn
  have hP : P.Pre := sect145_pre hi.pre _ hp (!e)
  have same {m : Nat} (hm : m ∈ P.S) (heq : rep145 P m = k) {u : S} {f : Bool}
      (hu : ∀ v, σ.Dom v → u v = xor (input11 m v) f) : Fixed τ u := by
    refine ⟨xor (xor d (kappa145 P m)) f, fun v hv => ?_⟩
    have hv' := ht.dom v hv
    have heq' : v (rep145 P m) = d := by rw [heq]; exact hd v hv
    rw [hu v (h.dom v hv'), input11, dom_colEq145 hP.chart hv' (rep_colEq145 P hm).2, heq']
    rfl
  have fx := same hiS rfl ha
  have fy := same hjS hrj hb
  have hs' := comp h ht
  change phi11 σ - phi11 ρ = 6 at he'
  exact ⟨τ, hs', both hs' fx fy, .inr ⟨by omega, fx, fy⟩⟩

theorem parityFix {σ : State145} (hi : Inst11 σ) {x : S}
    (hx : ∃ l, BoolLinearForm l ∧ Same σ x l) :
    ∃ τ, Sub σ τ ∧ Fixed τ x ∧ phi11 σ - phi11 τ ≤ 6 := by
  obtain ⟨l, hl, a, ha⟩ := hx
  by_cases hpiv : ∃ p ∈ σ.Fp, l (σ.dir p) = true
  · obtain ⟨p, hp, ho⟩ := hpiv
    obtain ⟨e, he⟩ : ∃ e, cost11 σ l p e ≤ 6 := by
      have hc := cost_avg11 hi l hp false
      by_cases h : cost11 σ l p false ≤ 6
      · exact ⟨false, h⟩
      · exact ⟨!false, by omega⟩
    refine ⟨_, netCutSub hi hl hp ho e, ⟨xor e a, fun v hv => ?_⟩, he⟩
    obtain ⟨hd, h⟩ := (cut_dom11 hi hl hp ho e v).mp hv
    rw [ha v hd, h]
  have hz : ∀ d ∈ chartDirs σ.Fp σ.dir, l d = false := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact Bool.eq_false_iff.mpr fun ho => hpiv ⟨p, hp, ho⟩
  refine ⟨σ, ⟨hi, fun _ h => h, fun _ _ => rfl, fun _ h => h, .inl rfl⟩,
    ⟨xor (l σ.x0) a, fun v hv => ?_⟩, by omega⟩
  rw [ha v hv]
  obtain ⟨mask, rfl⟩ := hv
  change xor (l (xorDir σ.x0 (spanShift (chartDirs σ.Fp σ.dir) mask))) a = _
  rw [hl.map_xor, lin_span_zero11 hl _ hz mask, Bool.xor_false]

end X11
