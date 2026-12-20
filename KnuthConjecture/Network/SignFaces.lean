import KnuthConjecture.Network.ReadBasis

set_option autoImplicit false

/-! # Acceptance and sign changes on primary faces -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthSpectrum KnuthEquality

variable {σ τ : State145} {i j p : Nat}

theorem generator (σ : State145) (hp : p ∈ σ.Fp) :
    CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) (σ.dir p) := by
  obtain ⟨v, hv⟩ := inDirectionSpan_of_mem (chartDirs σ.Fp σ.dir) (σ.dir p)
    (List.mem_map.mpr ⟨_, hp, rfl⟩)
  exact ⟨v, by funext t; simp [hv]⟩

theorem independent_pivot (h : Inst11 σ) (hz : aux145 σ = 0)
    (hd : σ.Re.length = σ.Fp.length) (hi : i ∈ σ.S) : i ∈ σ.Fp := by
  unfold aux145 at hz
  exact mem_of_length145 _ _ h.pre.chart.nodup h.pre.pivotsSub (by omega) i hi

theorem independent_accepts (h : Inst11 σ) (hz : aux145 σ = 0)
    (hd : σ.Re.length = σ.Fp.length) (hp : 4 < phi11 σ) : σ.Accepting := by
  have hh := phi_le h
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (show 0 < σ.Re.length by omega)
  have he (k) (hk : k ∈ σ.Re) := independent_pivot h hz hd (h.pre.realSub k hk)
  have hc (k) (hk : k ∈ σ.Re) := h.pre.chart.coordinate _ (he i hi) k (he k hk)
  obtain ⟨x, hx, hy, hv⟩ := free_sensitive h hp hi (generator σ (he i hi))
    (by rw [hc _ hi, unitDir_self]) (fun k hk hki => by rw [hc _ hk, unitDir_ne _ _ hki.symm])
  apply (accepts_point h).mpr
  cases ht : target σ x with
  | true => exact ⟨x, hx, ht⟩
  | false => exact ⟨_, hy, by rw [Bool.eq_not_of_ne hv.symm, ht]; rfl⟩

theorem independent_free (h : Inst37 σ) (hd : σ.Re.length = σ.Fp.length) : TriangleFree σ := by
  have hi := inst11_of_inst37 h
  have mem (k) (hk : k ∈ σ.Re) := independent_pivot hi h.noAux hd (h.normal.realSub k hk)
  have co (u) (hu : u ∈ σ.Re) (k) (hk : k ∈ σ.Re) :=
    h.normal.chart.coordinate u (mem u hu) k (mem k hk)
  intro x hx y hy z hz
  by_cases e : x = z
  · subst z
    refine ⟨y, mem _ hy, ?_⟩
    rw [co _ hy _ hy, unitDir_self, Bool.xor_true]
    simp
  by_cases f : y = z
  · subst z
    refine ⟨x, mem _ hx, ?_⟩
    rw [co _ hx _ hx, unitDir_self, Bool.true_xor]
    simp
  exact ⟨z, mem _ hz, by rw [co _ hz _ hx, co _ hz _ hy, co _ hz _ hz, unitDir_self,
    unitDir_ne _ _ (Ne.symm e), unitDir_ne _ _ (Ne.symm f)]; decide⟩

/-- If all signs can be flipped together, there is no triangle. -/
theorem free_of_flip {z : Bits}
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z)
    (hf : ∀ i ∈ σ.Re, z i = true) : TriangleFree σ := by
  intro i hi j hj k hk
  apply Classical.byContradiction
  intro hn
  let l := fun x : Bits => xor (xor (x i) (x j)) (x k)
  have hl : BoolLinearForm l := by
    refine ⟨rfl, fun x y => ?_⟩
    unfold l xorDir
    rw [xor_exchange (x i), xor_exchange]
  obtain ⟨v, hv⟩ := hz
  have h0 := linearForm_spanShift hl (chartDirs σ.Fp σ.dir) (by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
    have e : xor (σ.dir q i) (σ.dir q j) = σ.dir q k :=
      Classical.byContradiction fun h => hn ⟨q, hq, h⟩
    simp only [l, e, Bool.xor_self]) v
  have he : z = spanShift (chartDirs σ.Fp σ.dir) v := by funext t; simp [hv]
  rw [← he] at h0
  simp [l, hf _ hi, hf _ hj, hf _ hk] at h0

theorem balanced_flip (h : Inst11 σ) (hb : Balanced σ) :
    ∃ z, CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z ∧ ∀ i ∈ σ.Re, z i = true := by
  obtain ⟨v, _, hf⟩ := hb.2
  refine ⟨spanShift (chartDirs σ.Fp σ.dir) v, ⟨v, by funext t; simp⟩, ?_⟩
  intro i hi
  rw [spanShift_chart37]
  exact hf _ ((mem_freq h _).mpr (List.mem_map.mpr ⟨_, hi, rfl⟩))

theorem balanced_free (h : Inst11 σ) (hb : Balanced σ) : TriangleFree σ := by
  obtain ⟨_, hz, he⟩ := balanced_flip h hb
  exact free_of_flip hz he

theorem rejecting_balanced (h : Inst11 σ) (hz : aux145 σ = 0) (hp : 6 < phi11 σ)
    (hn : ¬σ.Accepting) : Balanced σ := by
  apply never_critical (full h hz) _ (by rwa [Q_eq h hz])
  intro y _ hy
  exact hn ((accepts_point h).mpr ⟨_, ⟨y, rfl⟩, (point_spec _ _).mpr hy⟩)

/-- A rejecting face with no collisions produces a shift fixing its
    coordinate and flipping every other real coordinate. -/
theorem rejecting_flip (h : Inst37 σ) (hp : 10 < phi11 σ) (hi : i ∈ σ.Re)
    (ht : Isolated σ i) (hm : p ∈ σ.Fp) (ho : σ.dir p i = true) {b : Bool}
    (hn : ¬(cut11 σ (input11 i) p b).Accepting) :
    spec σ (zerosM145 σ.Fp.length) % 3 ≠ 0 ∧
    ∃ z, CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z ∧ z i = false ∧
      ∀ k ∈ σ.Re, k ≠ i → z k = true := by
  let τ := cut11 σ (input11 i) p b
  have hc := inst11_of_inst37 h
  have sub : Sub σ τ := X11.netCutSub hc (coordinateEvaluation_boolLinear i) hm ho b
  obtain ⟨he, hz, hq⟩ := primary_forms_at h ht hi hm ho b
  have hb := rejecting_balanced sub.inst hz (show 6 < phi11 τ by
    change phi11 τ = _ at hq
    omega) hn
  constructor
  · intro h0
    have eq := hb.1
    rw [primary_coefficient hc hi hm ho b] at eq
    cases e : σ.sign i <;> cases b <;> simp [wt37, signZ, e] at eq <;> omega
  obtain ⟨z, hzd, hf⟩ := balanced_flip sub.inst hb
  have h0 : τ.Dom τ.x0 := ⟨[], by funext t; simp [spanShift_nil_right37]⟩
  have h1 := dom_translate h0 hzd
  have e : xorDir τ.x0 (xorDir τ.x0 z) = z := by funext t; simp [xorDir]
  have hv := difference_direction (sub.dom _ h0) (sub.dom _ h1)
  rw [e] at hv
  have val (x) (hx : τ.Dom x) : x i = b :=
    ((cut_dom11 hc (coordinateEvaluation_boolLinear i) hm ho b x).mp hx).2
  have fixed : z i = false := by
    rw [← e]
    change xor (τ.x0 i) (xorDir τ.x0 z i) = false
    rw [val _ h0, val _ h1, Bool.xor_self]
  exact ⟨z, hv, fixed,
    fun k hk hki => hf k ((he k).mpr ((List.mem_erase_of_ne hki).mpr (h.normal.realSub k hk)))⟩

#print axioms independent_accepts
#print axioms balanced_free
#print axioms rejecting_flip

end KnuthChart

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthSpectrum KnuthEquality

variable {σ : State145} {i j k : Nat}

theorem form_pair (σ : State145) (i j k : Nat) :
    xorM145 (form σ i) (form σ j) = form σ k ↔
      ∀ p ∈ σ.Fp, xor (σ.dir p i) (σ.dir p j) = σ.dir p k := by
  unfold xorM145 form form37
  rw [List.zipWith_map, List.zipWith_self, List.map_eq_map_iff]

theorem on_direction {z : Bits}
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z)
    (he : ∀ p ∈ σ.Fp, xor (σ.dir p i) (σ.dir p j) = σ.dir p k) :
    xor (z i) (z j) = z k := by
  obtain ⟨v, _, h, _⟩ := chart_shift (σ := σ) hz
  rw [← h, ← h, ← h, ← dotB_xorM145 _ _ _ (by simp [form, form37]),
    (form_pair _ _ _ _).mpr he]

theorem free_of_one_fixed (h : Isolated σ i) {z : Bits}
    (hz : CosetPts (fun _ => false) (chartDirs σ.Fp σ.dir) z)
    (hf : ∀ j ∈ σ.Re, j ≠ i → z j = true) : TriangleFree σ := by
  intro u hu v hv w hw
  apply Classical.byContradiction
  intro hn
  have he (p) (hp : p ∈ σ.Fp) : xor (σ.dir p u) (σ.dir p v) = σ.dir p w :=
    Classical.byContradiction fun e => hn ⟨p, hp, e⟩
  have eu : u ≠ i := by
    intro e
    subst u
    obtain ⟨p, hp, hne⟩ := h w hw v hv
    exact hne (by rw [← he p hp]; simp)
  have ev : v ≠ i := by
    intro e
    subst v
    obtain ⟨p, hp, hne⟩ := h u hu w hw
    exact hne (by rw [← he p hp]; simp)
  have ew : w ≠ i := by
    intro e
    subst w
    exact hn (h _ hu _ hv)
  have := on_direction hz he
  rw [hf _ hu eu, hf _ hv ev, hf _ hw ew] at this
  contradiction

/-- With nonzero constant coefficient, every moving frequency in a
    period must be the sum of two other real frequencies. -/
theorem period_triangle (h : Inst11 σ) (hc : spec σ (zerosM145 σ.Fp.length) % 3 ≠ 0)
    {v : List Bool} (hv : v ∈ allMasks σ.Fp.length)
    (hp : IsPeriod37 σ.Fp.length (spec σ) v)
    (hi : i ∈ σ.Re) (he : dotB (form σ i) v = true) : ¬Isolated σ i := by
  intro ht
  have hn := ((mem_freqs37 _ _ _).mp ((mem_freq h _).mpr
    (List.mem_map.mpr ⟨_, hi, rfl⟩))).2.2
  obtain ⟨s, hs, w, hw, hne, _, eq, hs', hw'⟩ := period_nus37 _ _ v hv hp _ _
    (mem_allMasks_iff145.mpr (length_zerosM145 _)) (mem_allMasks_iff145.mpr (length_form37 _ _ i))
    ((fix_supp37 _ _ _).mpr ⟨dotB_zerosM145 _ _, hc⟩) ((flip_supp37 _ _ _).mpr ⟨he, hn⟩)
  have h0 := (flip_supp37 _ _ _).mp hw'
  have hw0 : w ≠ zerosM145 σ.Fp.length := by
    intro e
    have := h0.1
    rw [e, dotB_zerosM145] at this
    contradiction
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((mem_freq h s).mp ((mem_freqs37 _ _ _).mpr
    ⟨mem_allMasks_iff145.mp hs, hne, ((fix_supp37 _ _ _).mp hs').2⟩))
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ((mem_freq h w).mp ((mem_freqs37 _ _ _).mpr
    ⟨mem_allMasks_iff145.mp hw, hw0, h0.2⟩))
  obtain ⟨p, hm, hne⟩ := ht j hj k hk
  rw [xor_zeros_left37 _ _ (length_form37 _ _ _)] at eq
  exact hne ((form_pair _ _ _ _).mp eq p hm)

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {n : Net} {a : Nat → Nat} {i p : Nat} {b : Bool}

theorem Reads.span_of_constant (ha : Reads σ n a) (hi : Inst37 σ) (h : Fit σ n)
    (hc : spec σ (zerosM145 σ.Fp.length) % 3 ≠ 0) (ht : TriangleFree σ) :
    Spans σ n a := by
  intro v hv ho
  have hp := ha.period h.run hv ho
  apply full h.inst hi.noAux _ hv
  intro w hw
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((mem_freq h.inst _).mp hw)
  exact Bool.eq_false_iff.mpr fun he =>
    period_triangle h.inst hc hv hp hj he (isolated_of_free ht hj)

theorem Reads.span_of_rejecting (ha : Reads σ n a) (hi : Inst37 σ) (h : Fit σ n)
    (hp : 10 < phi11 σ) (hr : i ∈ σ.Re) (ht : Isolated σ i)
    (hm : p ∈ σ.Fp) (ho : σ.dir p i = true)
    (hn : ¬(cut11 σ (input11 i) p b).Accepting) : Spans σ n a := by
  obtain ⟨hc, _, hz, _, hf⟩ := rejecting_flip hi hp hr ht hm ho hn
  exact ha.span_of_constant hi h hc (free_of_one_fixed ht hz hf)

#print axioms Reads.span_of_rejecting

end KnuthNet
