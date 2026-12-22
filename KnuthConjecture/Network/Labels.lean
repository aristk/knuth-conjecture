import KnuthConjecture.Network.GateMasks
import KnuthConjecture.Network.Expose

set_option autoImplicit false

/-! # Phase-independent differences in a network

A labelling predicts a difference on every wire. Neither the phases of
the linear equations nor the literals chosen at AND gates enter the rule.
The difference at the answer is left open until antiperiods are excluded.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

structure Labels (n : Net) (w : Bits) : Prop where
  rows : ∀ r ∈ n.R, parityOver r w = false
  gates : ∀ g ∈ n.G, w g.dst = xor (w g.a) (w g.b) ∧
    (g.conj = true → w g.a = false ∧ w g.b = false)

def LA (n : Net) : Prop :=
  ∃ w, Labels n w ∧ (∀ i ∈ n.X, w i = true) ∧ w n.o = false

def Symmetry (σ : State145) (n : Net) (a : Nat → Nat) : Prop :=
  ∃ z, Shift σ z ∧ z ≠ (fun _ => false) ∧
    ∃ w, Labels n w ∧ ∀ i ∈ n.X, w i = z (a i)

variable {σ : State145} {n m : Net} {a : Nat → Nat} {s : Sig} {D : Domain}
  {U X Y P : List Nat} {G : Program} {o : Nat} {R : Rows} {v : Values}
  {x y w z : Bits}

theorem Lin.unique (h : Lin X Y R P) (hu : ∀ i ∈ X, x i = y i)
    (he : ∀ r ∈ R, parityOver r x = parityOver r y) :
    ∀ i ∈ X ++ Y, x i = y i := by
  let t (i) := if i ∈ Y then y i else x i
  have eq (i) (hi : i ∈ X ++ Y) : t i = y i := by
    unfold t
    split
    · rfl
    exact hu _ ((List.mem_append.mp hi).resolve_right (by assumption))
  have ht : x = t := by
    apply h.square.det.eq (fun i hi => (ite_eq_right hi).symm)
    intro r hr
    exact (he _ hr).trans (par_congr fun i hi =>
      (eq i (h.rows _ (List.mem_flatten.mpr ⟨r,hr,hi⟩))).symm)
  exact fun i hi => (congrFun ht i).trans (eq i hi)

theorem Chain.labels (h : Chain U G o) (hs : Sound D v G) (hx : D x) (hy : D y)
    (hw : ∀ i ∈ U, xor (v x i) (v y i) = w i)
    (hg : ∀ g ∈ G, w g.dst = xor (w g.a) (w g.b) ∧
      (g.conj = true → w g.a = false ∧ w g.b = false)) :
    ∀ i ∈ U ++ ids G, xor (v x i) (v y i) = w i := by
  induction G generalizing U with
  | nil => simpa [ids] using hw
  | cons g G ih =>
    have head : Chain U [g] g.dst := ⟨h.1,h.2.1,h.2.2.1,List.mem_cons_self⟩
    have sound : Sound D v [g] := fun _ e => hs _ (List.mem_cons.mpr
      (.inl (List.mem_singleton.mp e)))
    have hh := head.diff sound hx hy w hw (fun _ e => hg _ (List.mem_cons.mpr
      (.inl (List.mem_singleton.mp e))))
    have hw' (i) (hi : i ∈ g.dst :: U) : xor (v x i) (v y i) = w i := by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hh
      exact hw _ hi
    have ll := ih h.2.2.2 hs.tail hw' (fun _ e => hg _ (List.mem_cons_of_mem _ e))
    intro i hi
    exact ll _ ((List.perm_middle (a := g.dst) (l₁ := U) (l₂ := ids G)).mem_iff.mp hi)

theorem Labels.diff (h : Labels n w) (hr : Runs D s n) (hx : D x) (hy : D y)
    (hw : ∀ i ∈ n.X, xor (n.v x i) (n.v y i) = w i) :
    ∀ i ∈ n.U ++ ids n.G, xor (n.v x i) (n.v y i) = w i :=
  hr.chain.labels hr.sound hx hy
    (hr.lin.unique (x := xorDir (n.v x) (n.v y)) hw
      (fun r he => (hr.holds.diff hx hy he).trans (h.rows r he).symm)) h.gates

theorem Labels.result (h : Labels n w) (hr : Runs D s n) (hx : D x) (hy : D y)
    (hw : ∀ i ∈ n.X, xor (n.v x i) (n.v y i) = w i) :
    xor (s x) (s y) = w n.o :=
  (hr.result.diff hx hy).trans (h.diff hr hx hy hw n.o hr.chain.answer)

theorem Runs.labels (hr : Runs D s n) (hx : D x) (hy : D y)
    (hg : ∀ g ∈ n.G, g.conj = true → n.v x g.a = n.v y g.a ∧ n.v x g.b = n.v y g.b) :
    Labels n (xorDir (n.v x) (n.v y)) := by
  refine ⟨fun _ h => hr.holds.diff hx hy h,?_⟩
  intro g hm
  have hop := hr.sound g hm
  unfold Box.ok Op at hop
  split at hop
  · rename_i hc
    obtain ⟨ha,hb⟩ := hg g hm hc
    obtain ⟨_,_,hh⟩ := hop
    have eq := hh.agree hx hy (by simp [wire,ha,hb])
    simp [xorDir,show n.v x g.dst = n.v y g.dst from eq,ha,hb]
  rename_i hc
  refine ⟨(hop.diff hx hy).trans ?_,fun e => (hc e).elim⟩
  exact xor_exchange _ _ _ _

theorem Reads.delta (ha : Reads σ n a) (hz : Shift σ z) (hx : σ.Dom x)
    (i) (hi : i ∈ n.X) : xor (n.v x i) (n.v (xorDir x z) i) = z (a i) :=
  ((ha i hi).2.diff hx (dom_translate hx hz)).trans (by simp [coord,xorDir])

theorem Symmetry.transfer (h : Symmetry σ m a) (hr : Runs σ.Dom (target σ) n)
    (ht : Runs σ.Dom (target σ) m) (ha : Reads σ n a) (hb : Reads σ m a)
    (hc : SameAnd n m) : Symmetry σ n a := by
  obtain ⟨z,hz,hn,w,hw,hi⟩ := h
  have hx := base σ
  have hy := dom_translate hx hz
  have he := hw.diff ht hx hy fun i hm => (hb.delta hz hx i hm).trans (hi i hm).symm
  refine ⟨z,hz,hn,_,hr.labels hx hy ?_,ha.delta hz hx⟩
  intro g hg hg'
  obtain ⟨ha',hb'⟩ := hc.signals g hg hg'
  have hu := (hc.mem hg').mpr hg
  obtain ⟨ea,eb⟩ := (hw.gates _ hu).2 hg'
  obtain ⟨ra,rb⟩ := box_refs hu m.o
  change n.port g.a _ = n.port g.a _ ∧ n.port g.b _ = n.port g.b _
  rw [← ha',← hb']
  exact ⟨bxor_false145 ((he _ (ht.chain.cover _ ra)).trans ea),
    bxor_false145 ((he _ (ht.chain.cover _ rb)).trans eb)⟩

#print axioms Symmetry.transfer

theorem period_all (hi : Inst37 σ) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length)
    (hz : Shift σ z) (hn : z ≠ fun _ => false)
    (he : ∀ x, σ.Dom x → target σ x = target σ (xorDir x z)) :
    Balanced σ ∧ ∀ i ∈ σ.S, z i = true := by
  obtain ⟨v,hv',hf,hm⟩ := chart_shift hz
  obtain ⟨p,hp,hz'⟩ := hz.nonzero (inst11_of_inst37 hi) hn
  have ne : v ≠ zerosM145 σ.Fp.length := by
    intro hh
    rw [← hf p,hh,dotB_zerosM_right145] at hz'
    contradiction
  have hp' : IsPeriod37 σ.Fp.length (spec σ) v := by
    intro y hy
    rw [← point_spec, ← point_spec, hm _ hy, he (σ.point y) ⟨y,rfl⟩]
  refine ⟨critical_of_period hi (by omega) hv' ne hp',?_⟩
  intro i hi'
  suffices z i ≠ false by simpa using this
  intro eq
  have h11 := inst11_of_inst37 hi
  have freq (j) (hj : j ∈ σ.S) := (mem_freq h11 _).mpr
    (List.mem_map.mpr ⟨_,real_of_mem hi hj,rfl⟩)
  have hh := period2f37 _ _ v hv' hp' _ (freq _ hi') ((hf _).trans eq)
    _ (freq _ (hi.normal.pivotsSub _ hp)) ((hf _).trans hz')
  rw [KnuthSpectrum.full_rank (full h11 hi.noAux),nc_eq h11] at hh
  omega

theorem Symmetry.classify (h : Symmetry σ n a) (hr : Runs σ.Dom (target σ) n)
    (ha : Reads σ n a) (hi : Inst37 σ) (hk : σ.Re.length + 3 ≤ 2 * σ.Fp.length) :
    Anti σ ∨ Balanced σ ∧ LA n := by
  obtain ⟨z,hz,hn,w,hw,hin⟩ := h
  have he (x) (hx : σ.Dom x) := hw.result hr hx (dom_translate hx hz)
    (fun i hm => (ha.delta hz hx i hm).trans (hin i hm).symm)
  cases hv : w n.o with
  | true => exact .inl ⟨z,hz,fun x hx => (he x hx).trans hv⟩
  | false =>
    obtain ⟨hb,flip⟩ := period_all hi hk hz hn
      (fun x hx => bxor_false145 ((he x hx).trans hv))
    exact .inr ⟨hb,w,hw,fun i hi => (hin i hi).trans (flip _ (ha _ hi).1),hv⟩

theorem Anti.limit (h : Anti σ) (hi : Inst37 σ) : phi11 σ ≤ 20 := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨v,hv,_,hm⟩ := chart_shift hz
  rw [← Q_eq (inst11_of_inst37 hi) hi.noAux]
  apply KnuthSpectrum.anti_bound hv
  intro y hy
  rw [← point_spec, Ne, ← point_spec, hm _ hy]
  have := he (σ.point y) ⟨y,rfl⟩
  cases h1 : target σ (σ.point y) <;> cases h2 : target σ (xorDir (σ.point y) z) <;>
    simp_all only [Bool.false_xor,Bool.xor_self,Bool.false_eq_true,not_false_eq_true,
      not_true_eq_false, iff_self]

#print axioms Symmetry.classify
#print axioms Anti.limit

/-- If no nonzero shift fixes the linear parts of all AND arguments,
    then every list covering these arguments contains at least f names. -/
theorem CoversAnd.rank {W : List Nat} (hc : CoversAnd n.G W) (hi : Inst37 σ)
    (hr : Runs σ.Dom (target σ) n) (hy : n.Y = []) (hs : ¬Symmetry σ n a) :
    σ.Fp.length ≤ W.length := by
  obtain ⟨b,hb,he,hg⟩ := hr.chain.parts (l := fun i => coord (a i))
    (fun _ => coordinateEvaluation_boolLinear _)
  let B := chartDirs σ.Fp σ.dir
  let L := W.map (fun i => B.map (b i))
  have hl : ∀ l ∈ L, l.length = σ.Fp.length := by
    intro l hm
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
    simp [B,chartDirs]
  suffices hh : Ann0_145 σ.Fp.length L by
    simpa [L] using length_ge_of_ann0_145 _ L hl hh
  intro v hv ho
  let z := spanShift B v
  have hz : Shift σ z := ⟨v, by funext i; simp [z,B]⟩
  have zero (i) (hm : i ∈ W) : b i z = false := by
    rw [show z = spanShift B v from rfl,linear_dot11 (hb _)]
    exact ho _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
  have hn : z = fun _ => false := by
    apply Classical.byContradiction
    intro hn
    apply hs
    refine ⟨z,hz,hn,fun i => b i z,⟨?_,?_⟩,
      fun i hm => congrFun (he i (List.mem_append_left _ hm)) z⟩
    · have hnil := hr.lin.square.size
      rw [hy,List.length_nil] at hnil
      simp [List.eq_nil_of_length_eq_zero hnil]
    intro g hm
    rw [hg _ hm]
    split
    · rename_i h
      have hh := hc g hm h
      simp [zero _ hh.1,zero _ hh.2]
    · rename_i h; simp [h]
  apply full (inst11_of_inst37 hi) hi.noAux v hv
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((mem_freq (inst11_of_inst37 hi) _).mp hu)
  rw [← spanShift_chart37]
  exact congrFun hn i

#print axioms CoversAnd.rank

end KnuthNet
