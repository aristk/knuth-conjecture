import KnuthConjecture.LowerBound.Tail

set_option autoImplicit false
namespace X11
open ValidateWeightedGENormalization (referencesInput)

private theorem phase_comp {τ : State145} {x y z : S} (hx : Same τ x y) (hy : Same τ y z) :
    Same τ x z := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨xor b a, fun v hv => by rw [ha v hv, hb v hv, Bool.xor_assoc]⟩

def Available (τ : State145) (I : List Nat) (c : Circuit) (x : S) : Prop :=
  ∃ w : Wire, wireRefOk c.length w ∧ (∀ i, w = .inp i → i ∈ I) ∧
    Same τ x (fun v => wv11 c v w)

structure Pool (τ : State145) (I : List Nat) (c : Circuit) (E : List S) : Prop where
  wf : WF c
  cover : ∀ i, referencesInput c i = true → i ∈ I
  has : ∀ x ∈ E, Available τ I c x

variable {σ τ : State145} {I : List Nat} {c : Circuit} {E L T : List S} {x y z : S}

theorem fixed_avail (hx : Fixed τ x) : Available τ I c x := by
  obtain ⟨b, hb⟩ := hx
  refine ⟨.const b, trivial, by simp, false, fun v hv => ?_⟩
  rw [hb v hv, Bool.xor_false]
  rfl

theorem Available.phase (hy : Available τ I c y) (hx : Same τ x y) :
    Available τ I c x := by
  obtain ⟨w, hw, hi, he⟩ := hy
  exact ⟨w, hw, hi, phase_comp hx he⟩

private theorem Pool.fan (p : Pool τ I c E) (hz : Available τ I c z)
    (hl : ∀ u ∈ L, Same τ u z) (ht : T.Perm (L ++ E)) : Pool τ I c T := by
  refine ⟨p.wf, p.cover, fun u hu => ?_⟩
  rcases List.mem_append.mp (ht.mem_iff.mp hu) with h | h
  · exact hz.phase (hl u h)
  · exact p.has u h

theorem Available.snoc (hx : Available τ I c x) (g : GateDef) :
    Available τ I (c ++ [g]) x := by
  obtain ⟨w, hw, hi, b, hb⟩ := hx
  refine ⟨w, ?_, hi, b, fun v hv => ?_⟩
  · cases w <;> simp [wireRefOk] at hw ⊢
    omega
  rw [hb v hv]
  cases w with
  | gate j =>
    change j < c.length at hw
    simp only [wv11, runCircuitAux_snoc, getWire]
    rw [getD_append_lt _ _ _ j (by rw [runCircuitAux_length]; exact hw)]
  | _ => rfl

theorem Pool.appendGate (p : Pool τ I c (x :: y :: E)) (f : GateFn)
    (hz : Same τ z (fun v => evalGate f (x v) (y v))) :
    ∃ g : GateDef, Pool τ I (c ++ [g]) E ∧ Available τ I (c ++ [g]) z := by
  obtain ⟨u, hu, hui, a, ha⟩ := p.has x (by simp)
  obtain ⟨w, hw, hwi, b, hb⟩ := p.has y (by simp)
  let g : GateDef := ⟨flipFn145 f a b, u, w⟩
  refine ⟨g, ⟨WFFrom_append_singleton 0 c g p.wf (by rw [Nat.zero_add]; exact hu)
    (by rw [Nat.zero_add]; exact hw), ?_, fun k hk =>
      (p.has k (by simp [hk])).snoc g⟩, ?_⟩
  · intro i hi
    obtain ⟨d, hd, he⟩ := (referencesInput_iff145 _ _).mp hi
    rcases List.mem_append.mp hd with hd | hd
    · exact p.cover i ((referencesInput_iff145 _ _).mpr ⟨d, hd, he⟩)
    rw [List.mem_singleton.mp hd] at he
    exact he.elim (hui i) (hwi i)
  refine ⟨.gate c.length, by simp [wireRefOk], by simp, phase_comp hz ⟨false, ?_⟩⟩
  intro v hv
  simp only [ha v hv, hb v hv, Bool.xor_false, wv11, getWire, runCircuitAux_snoc, List.nil_append]
  have ht := getD_append_eq (runCircuitAux v [] c)
    (evalGate g.fn (wv11 c v u) (wv11 c v w)) false
  rw [runCircuitAux_length] at ht
  exact (evalGate_flip145 f _ _ a b).symm.trans ht.symm

private theorem fixed_phase (h : Same τ x y) (hf : Fixed τ y) : Fixed τ x := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨a, ha⟩ := hf
  exact ⟨xor a b, fun v hv => by rw [hb v hv, ha v hv]⟩

private theorem unit_wt (τ : State145) (x : S) : wt τ x ≤ 1 := by
  unfold wt
  split <;> omega

/-- Each nonconstant input pays one unit. Two such units pay for the new
    gate and its signal; a single one suffices for a signed bypass. -/
private theorem Pool.gate (p : Pool τ I c (x :: y :: E)) (f : GateFn)
    (hz : Same τ z (fun v => evalGate f (x v) (y v))) :
    ∃ d : Circuit, Pool τ I d E ∧ Available τ I d z ∧
      d.length + wt τ z ≤ c.length + wt τ x + wt τ y := by
  have pe : Pool τ I c E := ⟨p.wf, p.cover, fun k hk => p.has k (by simp [hk])⟩
  have h1 := unit_wt τ z
  by_cases hx : Fixed τ x
  · obtain ⟨a, ha⟩ := hx
    refine ⟨c, pe, ?_⟩
    by_cases hy : Fixed τ y
    · obtain ⟨b, hb⟩ := hy
      have h0 : Fixed τ z :=
        fixed_phase hz ⟨evalGate f a b, fun v hv => by simp only [ha v hv, hb v hv]⟩
      exact ⟨fixed_avail h0, by rw [wt, ite_eq_left h0]; omega⟩
    refine ⟨?_, by rw [show wt τ y = 1 from ite_eq_right hy]; omega⟩
    rcases evalGate_const_fst_dichotomy f a with ⟨t, ht⟩ | ⟨b, hb⟩
    · exact (p.has y (by simp)).phase (phase_comp hz
        ⟨t, fun v hv => by simp only [ha v hv, ht]⟩)
    · exact fixed_avail (fixed_phase hz ⟨b, fun v hv => by simp only [ha v hv, hb]⟩)
  by_cases hy : Fixed τ y
  · obtain ⟨b, hb⟩ := hy
    refine ⟨c, pe, ?_, by rw [show wt τ x = 1 from ite_eq_right hx]; omega⟩
    rcases evalGate_const_snd_dichotomy f b with ⟨t, ht⟩ | ⟨a, ha⟩
    · exact (p.has x (by simp)).phase (phase_comp hz
        ⟨t, fun v hv => by simp only [hb v hv, ht]⟩)
    · exact fixed_avail (fixed_phase hz ⟨a, fun v hv => by simp only [hb v hv, ha]⟩)
  obtain ⟨g, pg, hg⟩ := p.appendGate f hz
  refine ⟨_, pg, hg, ?_⟩
  rw [show wt τ x = 1 from ite_eq_right hx, show wt τ y = 1 from ite_eq_right hy]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- The input list can overcount repeated atoms. Its length is charged
    at introduction, so no later gate needs to pay for an input. -/
theorem net_pool {n : Nat} (hn : Net τ E n) :
    ∃ (I : List Nat) (c : Circuit), (∀ i ∈ I, i ∈ τ.S) ∧
      Pool τ I c E ∧ c.length + I.length ≤ n := by
  induction hn with
  | nil => exact ⟨[], [], by simp, ⟨trivial, by simp [referencesInput], by simp⟩, by simp⟩
  | @atom E L T n x _ hx hl ht ih =>
    obtain ⟨I, c, hi, p, hc⟩ := ih
    rcases hx with h | ⟨i, his, he⟩
    · exact ⟨I, c, hi, p.fan (fixed_avail h) hl ht, by omega⟩
    have q : Pool τ (i :: I) c E := by
      refine ⟨p.wf, fun k hk => List.mem_cons_of_mem _ (p.cover k hk), fun u hu => ?_⟩
      obtain ⟨w, hw, hk, hs⟩ := p.has u hu
      exact ⟨w, hw, fun j hj => List.mem_cons_of_mem _ (hk j hj), hs⟩
    have a : Available τ (i :: I) c x := ⟨.inp i, trivial, by simp, he⟩
    exact ⟨i :: I, c, by simpa [his] using hi, q.fan a hl ht, by simp; omega⟩
  | @gate E L T n x y z _ hz hl ht ih =>
    obtain ⟨I, c, hi, p, hc⟩ := ih
    have he : Same τ z (fun v => evalGate (.xorLike false) (x v) (y v)) := by
      simpa only [evalGate, Bool.xor_false] using (show Same τ z (fun v => xor (x v) (y v)) from hz)
    obtain ⟨g, q, a⟩ := p.appendGate _ he
    exact ⟨I, _, hi, q.fan a hl ht, by simp; omega⟩

private theorem phase_sub (ht : Sub σ τ) (hs : Same σ x y) : Same τ x y := by
  obtain ⟨a, ha⟩ := hs
  exact ⟨a, fun v hv => ha v (ht.dom v hv)⟩

private theorem phase_wt (hs : Same τ x y) : wt τ x ≤ wt τ y := by
  by_cases h : Fixed τ y
  · simp only [wt, ite_eq_left h, ite_eq_left (fixed_phase hs h), Nat.le_refl]
  rw [show wt τ y = 1 from ite_eq_right h]
  exact unit_wt _ _

private theorem mass_le (τ : State145) (E : List S) : mass τ E ≤ E.length := by
  induction E with
  | nil => simp [mass]
  | cons x E ih =>
    have := unit_wt τ x
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem fan_mass (hl : ∀ u ∈ L, Same τ u z) (hne : L ≠ []) :
    mass τ L + 1 ≤ L.length + wt τ z := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons u L =>
    have h := phase_wt (hl u List.mem_cons_self)
    have hm := mass_le τ L
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons] at hm ⊢
    omega

/-- Keep a possible final mark in the inequality. Even before excluding
    a constant output this loses at most one unit. -/
private theorem tail_pool {J : List Nat} {out : S} {m : Nat} (ht : Sub σ τ) (ho : Tail σ out E m J)
    (p : Pool τ I c E) :
    ∃ d : Circuit, Pool τ I d [out] ∧
      d.length + E.length + wt τ out ≤ c.length + m + mass τ E + 1 ∧
      (Bonus σ τ J → d.length + E.length + wt τ out ≤ c.length + m + mass τ E) := by
  induction ho generalizing c with
  | done hs =>
    have hz := phase_sub ht hs
    refine ⟨c, ⟨p.wf, p.cover, fun u hu => ?_⟩, ?_⟩
    · rw [List.mem_singleton.mp hu]
      exact (p.has _ List.mem_cons_self).phase hz
    have := phase_wt hz
    simp [mass, Bonus]
    omega
  | @step J j E L T n x y z f _ hz hl hne hp gain ih =>
    obtain ⟨d,q,a,hd,skip⟩ : ∃ d : Circuit, Pool τ I d E ∧ Available τ I d z ∧
        d.length + wt τ z ≤ c.length + wt τ x + wt τ y ∧
        (Fixed τ z → d.length = c.length) := by
      by_cases fixed : Fixed τ z
      · exact ⟨c,⟨p.wf,p.cover,fun u hu => p.has u (.tail _ (.tail _ hu))⟩,
          fixed_avail fixed,by rw [show wt τ z = 0 from ite_eq_left fixed]; omega,fun _ => rfl⟩
      obtain ⟨d,q,a,hd⟩ := p.gate f (phase_sub ht hz)
      exact ⟨d,q,a,hd,fun e => (fixed e).elim⟩
    have hl' : ∀ u ∈ L, Same τ u z := fun u hu => phase_sub ht (hl u hu)
    obtain ⟨r, pr, hr, strict⟩ := ih (q.fan a hl' hp)
    refine ⟨r, pr, ?_⟩
    have hlm := fan_mass hl' hne
    have hlen := hp.length_eq
    rw [List.length_append] at hlen
    have hm := (hp.map (wt τ)).sum_nat
    rw [List.map_append, List.sum_append] at hm
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons] at hlm hr strict ⊢
    constructor
    · omega
    rintro ⟨i,hi,gi⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · obtain ⟨fix,save⟩ := gain τ gi
      have := skip fix
      have wz : wt τ z = 0 := ite_eq_left fix
      rcases save with many | nx | ny
      · have zero : mass τ L = 0 := by
          have all : ∀ t ∈ L, Fixed τ t := fun t hm => fixed_phase (hl' _ hm) fix
          suffices ∀ U : List S, (∀ t ∈ U, Fixed τ t) → mass τ U = 0 from this L all
          intro U
          induction U with
          | nil => intro; rfl
          | cons u U ih =>
            intro hu
            change wt τ u + mass τ U = 0
            rw [show wt τ u = 0 from ite_eq_left (hu u (.head _)), ih (fun t ht => hu t (.tail _ ht))]
        unfold mass at zero
        omega
      · have : wt τ x = 1 := ite_eq_right nx
        omega
      · have : wt τ y = 1 := ite_eq_right ny
        omega
    · have := strict ⟨i,hi,gi⟩
      omega

private theorem output_not_linear (ht : Sub σ τ) (hp : 10 < phi11 τ)
    {l : S} (hl : BoolLinearForm l) (hs : Same τ (circuitOutput σ.c) l) : False := by
  obtain ⟨a, ha⟩ := hs
  exact (Int.not_le.mpr hp) (affine11_out τ ht.inst (outAffine_of_linear11 hl a
    (fun v hv => (ht.target v hv).trans (ha v hv))))

theorem output_not_fixed (ht : Sub σ τ) (hp : 10 < phi11 τ) :
    ¬ Fixed τ (circuitOutput σ.c) := by
  rintro ⟨a, ha⟩
  exact output_not_linear ht hp (l := fun _ => false) ⟨rfl, fun _ _ => rfl⟩
    ⟨a, fun v hv => by simp only [ha v hv, Bool.false_xor]⟩

/-- Repoint the output at its representing gate, folding its phase into
    that gate. Truncation uses only inputs already charged to the pool. -/
theorem output_pool (ht : Sub σ τ) (hp : 10 < phi11 τ) (hi : ∀ i ∈ I, i ∈ τ.S)
    (p : Pool τ I c [circuitOutput σ.c]) :
    ∃ d : Circuit, Inst11 { τ with c := d } ∧ vWeight37 { τ with c := d } ≤ c.length + I.length := by
  obtain ⟨w, hw, _, he⟩ := p.has _ List.mem_cons_self
  cases w with
  | const b =>
    exact (output_not_fixed ht hp (fixed_phase he ⟨b, fun _ _ => rfl⟩)).elim
  | inp i =>
    exact (output_not_linear ht hp (l := input11 i) ⟨rfl, fun _ _ => rfl⟩ he).elim
  | gate k =>
    change k < c.length at hw
    obtain ⟨a, ha⟩ := he
    let d := truncBias k a (c.get ⟨k, hw⟩) c
    have hc : ∀ i, referencesInput d i = true → i ∈ I :=
      fun i h => p.cover i (referencesInput_truncBias_imp c k hw a i h)
    refine ⟨d, ht.inst.replace (WFFrom_truncBias c p.wf k hw a) ?_
      (fun i h => hi i (hc i h)), Nat.add_le_add ?_ ?_⟩
    · intro v hv
      exact (circuitOutput_truncBias v c p.wf k hw a).trans
        ((ht.target v hv).trans (ha v hv)).symm
    · change d.length ≤ c.length
      unfold d
      rw [truncBias_length k a _ c (Nat.le_of_lt hw)]
      exact hw
    · exact nodup_length_le145 (τ.S.filter (referencesInput d)) I
        (ht.inst.pre.Snodup.filter _) (fun i h => hc i (List.mem_filter.mp h).2)

theorem compileX {J : List Nat} {σ τ : State145} {E : List S} {n m : Nat} (h : Min11 σ) (ht : Sub σ τ)
    (hd : τ.Fp.length < σ.Fp.length)
    (hn : ∃ L, Net τ L n ∧ ∀ x ∈ E, Fixed τ x ∨ x ∈ L)
    (ho : Tail σ (circuitOutput σ.c) E m J)
    (extra : Nat) (he : extra ≤ 1) (hg : extra = 1 → Bonus σ τ J)
    (hc : (n : Int) + m + mass τ E + (phi11 σ - phi11 τ) ≤ (vWeight37 σ : Int) + E.length + extra) :
    False := by
  obtain ⟨L, hn, hl⟩ := hn
  obtain ⟨I, c, hi, p, hcost⟩ := net_pool hn
  have pe : Pool τ I c E := ⟨p.wf, p.cover, fun x hx =>
    (hl x hx).elim fixed_avail (p.has x)⟩
  obtain ⟨d, q, htail, strict⟩ := tail_pool ht ho pe
  have total : d.length + E.length + wt τ (circuitOutput σ.c) + extra ≤
      c.length + m + mass τ E + 1 := by
    by_cases one : extra = 1
    · have := strict (hg one); omega
    · omega
  have hp : 10 < phi11 τ := by
    have hb := h.bad
    unfold pot11 at hb
    omega
  rw [show wt τ (circuitOutput σ.c) = 1 from ite_eq_right (output_not_fixed ht hp)] at total
  obtain ⟨r, hr, hwt⟩ := output_pool ht hp hi q
  have hloss := h.loss hr hd
  change (vWeight37 σ : Int) - vWeight37 { τ with c := r } < phi11 σ - phi11 τ at hloss
  omega

end X11
