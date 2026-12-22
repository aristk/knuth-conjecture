import KnuthConjecture.LowerBound.Chart9
import KnuthConjecture.LowerBound.Nine

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace C9
open X11
variable {σ : State145} {m d e q t u i j k p : Nat} {a b c : Bool} {w : Wire}

private def Build (σ : State145) (I : List Nat) (x : Signal11) : Prop :=
  ∀ C E, Pool σ I C E → ∃ D, Pool σ I D (x :: E)

private theorem buildGate {I : List Nat} {x y : Signal11}
    (hx : Build σ I x) (hy : Build σ I y) (f : GateFn) :
    Build σ I (fun v => evalGate f (x v) (y v)) := by
  intro C E pool
  obtain ⟨D,pd⟩ := hy C E pool
  obtain ⟨F,pf⟩ := hx D _ pd
  obtain ⟨g,pg,hg⟩ := pf.appendGate f (z := fun v => evalGate f (x v) (y v))
    ⟨false,fun _ _ => (Bool.xor_false _).symm⟩
  refine ⟨_,pg.wf,pg.cover,fun z hz => ?_⟩
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hg
  · exact pg.has _ hz

/-- Only existence matters for the provisional circuit of a recharted instance. -/
private theorem buildOn (σ : State145) (I L : List Nat) (sub : ∀ i ∈ L, i ∈ I)
    (x : Signal11) (dep : ∀ v y, (∀ i ∈ L, v i = y i) → x v = x y) : Build σ I x := by
  induction L generalizing x with
  | nil =>
    intro C E pool
    refine ⟨C,pool.wf,pool.cover,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact fixed_avail ⟨_,fun v _ => dep v (fun _ => false) (by simp)⟩
    · exact pool.has z hz
  | cons i L ih =>
    let y (b : Bool) (v : Point) := x (fun j => if j = i then b else v j)
    have h (b) : Build σ I (y b) := by
      apply ih (fun j hj => sub j (.tail _ hj))
      intro v u eq
      apply dep
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simp
      · simp [eq j hj]
    have hi : Build σ I (input11 i) := by
      intro C E pool
      refine ⟨C,pool.wf,pool.cover,fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨.inp i,trivial,fun j eq => by cases eq; exact sub i (.head _),
          false,fun _ _ => (Bool.xor_false _).symm⟩
      · exact pool.has _ hz
    have h0 := buildGate hi (h false) (.andLike true false false)
    have h1 := buildGate hi (h true) (.andLike false false false)
    have hh := buildGate h0 h1 (.xorLike false)
    refine Eq.mp (congrArg (Build σ I) ?_) hh
    funext v
    have eq : y (v i) v = x v := by
      unfold y
      congr 1
      funext j
      split <;> simp_all only
    cases hv : v i <;> simp [evalGate, input11, hv] at eq ⊢ <;> exact eq

private theorem provisional (σ : State145) :
    ∃ C, WF C ∧ (∀ i, referencesInput C i = true → i ∈ σ.Re) ∧
      ∀ v, σ.Dom v → circuitOutput C v = GMOD3 σ.sign σ.r σ.Re v := by
  obtain ⟨C,pool⟩ := buildOn σ σ.Re σ.Re (fun _ hi => hi) _
    (GMOD3_congr_on σ.sign σ.r σ.Re) [] [] ⟨by constructor,by simp [referencesInput],by simp⟩
  obtain ⟨w,ok,cover,b,val⟩ := pool.has _ (.head _)
  let g : GateDef := ⟨.xorLike b,w,.const false⟩
  refine ⟨C ++ [g], WFFrom_append_singleton 0 C g pool.wf (by rw [Nat.zero_add]; exact ok)
    trivial, ?_, ?_⟩
  · intro i hi
    obtain ⟨z,hz,r⟩ := (referencesInput_iff145 _ _).mp hi
    rcases List.mem_append.mp hz with hz | hz
    · exact pool.cover i ((referencesInput_iff145 _ _).mpr ⟨z,hz,r⟩)
    rw [List.mem_singleton.mp hz] at r
    exact cover i (r.resolve_right (by simp [g]))
  intro v hv
  rw [val v hv]
  simp [circuitOutput, runCircuitAux_snoc, g, evalGate, wv11, getWire]

private theorem project (hσ : Inst11 σ) (hkS : k ∈ σ.S) (hk : k ∉ σ.Re)
    (determined : ∀ x y, σ.Dom x → σ.Dom y → (∀ i ∈ σ.S, i ≠ k → x i = y i) → x k = y k) :
    ∃ ω : State145, Inst11 ω ∧ ω.Fp.length = σ.Fp.length ∧ ω.S = σ.S.erase k ∧
      phi11 ω = phi11 σ + 6 ∧ (∀ x, ω.Dom x ↔ σ.Dom x) ∧
      ∀ x, ω.Dom x → circuitOutput ω.c x = circuitOutput σ.c x := by
  have h := hσ.pre
  obtain ⟨F, dir, hc, hs, hl, hm, hmax, _⟩ :=
    exists_max145 [] (σ.S.erase k) (by simp) _ σ.Fp σ.dir rfl h.chart
      (fun _ _ _ _ hk => by cases hk)
  have hkF : k ∉ F := by
    intro hp
    have hz := hmax k hp (fun he => ((List.Nodup.mem_erase_iff h.Snodup).mp he).1 rfl)
    let y := xorDir σ.x0 (dir k)
    have hy : σ.Dom y := by
      apply (hs σ.x0 y).mp
      obtain ⟨n, hn⟩ := inDirectionSpan_of_mem (chartDirs F dir) (dir k)
        (List.mem_map.mpr ⟨k, hp, rfl⟩)
      exact ⟨n, by funext i; simp [y, xorDir, hn]⟩
    have hx : σ.Dom σ.x0 :=
      ⟨[], by funext u; rw [spanShift_eq_dotB, dotB_nil_right, Bool.xor_false]⟩
    have he := determined y σ.x0 hy hx (fun i hi ne => by
      simp [y,xorDir,hz i ((List.mem_erase_of_ne ne).mpr hi)])
    simp [y,xorDir,hc.coordinate k hp k hp,unitDir] at he
  have hFS : ∀ q ∈ F, q ∈ σ.S.erase k := by
    intro q hq
    rcases hm q hq with hp | hp
    · exact (List.mem_erase_of_ne (fun e : q = k => hkF (e ▸ hq))).mpr (h.pivotsSub q hp)
    · exact hp
  have hr : ∀ i ∈ σ.Re, i ∈ σ.S.erase k := fun i hi =>
    (List.mem_erase_of_ne (fun e : i = k => hk (e ▸ hi))).mpr (h.realSub i hi)
  obtain ⟨C,wf,cov,out⟩ := provisional σ
  let ω : State145 := { σ with c := C, S := σ.S.erase k, Fp := F, dir := dir }
  have hw : ω.Pre := by
    refine ⟨wf, h.Snodup.erase k, h.Renodup, hr, fun i hi => hr i (cov i hi), hc, hFS, ?_⟩
    exact (CorrectOnCoset_iff_pts _ _ _ _ _ _).mpr (fun y hy => out y ((hs _ y).mp hy))
  refine ⟨ω, ⟨hw, ?_, ?_⟩, hl, rfl, ?_, hs σ.x0,fun x hx =>
    (hw.output hx).trans (h.output ((hs _ x).mp hx)).symm⟩
  · intro i hi
    refine (zeroCol_false145 F dir i).mp ?_
    rw [zeroCol_same145 σ.Fp F σ.dir dir h.chart hc hs]
    exact (zeroCol_false145 _ _ _).mpr (hσ.nonzero i (List.mem_of_mem_erase hi))
  · intro i hi j hj hij
    refine Classical.byContradiction (fun hne => ?_)
    have he : colEq145 F dir i j = true :=
      (colEq_true145 _ _ _ _).mpr (fun q hq => Classical.byContradiction (fun hn => hne ⟨q, hq, hn⟩))
    rw [colEq_same145 σ.Fp F σ.dir dir h.chart hc hs] at he
    obtain ⟨q, hq, hn⟩ := hσ.distinct i (List.mem_of_mem_erase hi) j (List.mem_of_mem_erase hj) hij
    exact hn ((colEq_true145 _ _ _ _).mp he q hq)
  · have hle := nodup_length_le145 _ _ h.Renodup hr
    have hlen := List.length_erase_of_mem hkS
    have hpos := List.length_pos_of_mem hkS
    simp only [phi11, aux145, ω, hl]
    omega

private theorem recoverInput (h : Min11 σ) (f : Fork σ m d e a b c)
    (pd : Pair9 (σ.c[d]'f.dl) (.gate q) (.gate t)) (lt : t < q)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (hq : q < σ.c.length) (rq : Reads σ.c[q] (.inp i))
    (reads : ∀ g (hg : g < σ.c.length), g < q → Reads σ.c[g] (.inp i) → g = u ∨ g = e)
    (x y : Point) (agree : ∀ l, referencesInput σ.c l = true → l ≠ i → x l = y l)
    (deq : gv11 σ.c d x = gv11 σ.c d y) : x i = y i := by
  have wf := h.inst.pre.wf
  have qd : q < d := pd.ok wf
  have qm := Nat.lt_trans qd f.dm
  have safe (g r : Nat) (hg : g < σ.c.length) (gm : g < m) (gne : g ≠ e)
      (read : Reads σ.c[g] (.gate r)) : r ≠ u ∧ r ≠ e := by
    constructor
    · rintro rfl
      exact gne (only f.swap.dl hg pe.read pu read)
    · rintro rfl
      exact (Nat.ne_of_lt gm) (f.swap.sole hg read)
  have port (g : Nat) (hg : g < σ.c.length) (gm : g < m) (gne : g ≠ e)
      (ih : ∀ r < g, r ≠ u → r ≠ e → gv11 σ.c r x = gv11 σ.c r y)
      (z : Wire) (read : Reads σ.c[g] z) (ne : z ≠ .inp i) :
      wv11 σ.c x z = wv11 σ.c y z := by
    cases z with
    | const => rfl
    | inp l =>
      exact agree l ((referencesInput_iff145 _ _).mpr ⟨_,List.getElem_mem hg,read⟩)
        (fun eq => ne (congrArg Wire.inp eq))
    | gate r =>
      have hr : r < g := by
        have ok := WFFrom_get 0 σ.c wf g hg
        simp only [List.get_eq_getElem] at ok
        rcases read with l | l
        · rw [l] at ok; simpa [wireRefOk] using ok.1
        · rw [l] at ok; simpa [wireRefOk] using ok.2
      have sr := safe g r hg gm gne read
      exact ih r hr sr.1 sr.2
  have stable (g : Nat) (gq : g < q) (gu : g ≠ u) (ge : g ≠ e) :
      gv11 σ.c g x = gv11 σ.c g y := by
    induction g using Nat.strongRecOn with
    | ind g ih =>
      have hg := Nat.lt_trans gq hq
      have aux := port g hg (Nat.lt_trans gq qm) ge
        (fun r rg => ih r rg (Nat.lt_trans rg gq))
      have nr : ¬ Reads σ.c[g] (.inp i) := fun r => (reads g hg gq r).elim gu ge
      rw [gv_eval11 wf hg,gv_eval11 wf hg,aux _ (.inl rfl) (fun l => nr (.inl l)),
        aux _ (.inr rfl) (fun l => nr (.inr l))]
  have st := safe d t f.dl f.dm f.ne pd.swap.read
  have sq := safe d q f.dl f.dm f.ne pd.read
  obtain ⟨z,pz⟩ : ∃ z, Pair9 σ.c[q] (.inp i) z := by
    rcases rq with r | r
    · exact ⟨_,.inl ⟨r,rfl⟩⟩
    · exact ⟨_,.inr ⟨r,rfl⟩⟩
  have zeq := port q hq qm sq.2 stable z pz.swap.read (pz.ne (h.operands hq).2).symm
  obtain ⟨s,hs⟩ := f.first d f.dl f.dm
  obtain ⟨s',hs'⟩ := f.first q hq qm
  rw [pd.value wf hs,pd.value wf hs,wv_gate11,wv_gate11,wv_gate11,wv_gate11,
    stable t lt st.1 st.2,pz.value wf hs',pz.value wf hs',zeq] at deq
  exact bxor_cancel145 (bxor_cancel145 (bxor_cancel145 (bxor_cancel145 deq)))

/-- The earlier operand and the other input of q determine i on a section of d.
    Hence deleting the cancelled group preserves all directions of that section. -/
theorem recover (h : Min11 σ) (f : Fork σ m d e a b c)
    (pd : Pair9 (σ.c[d]'f.dl) (.gate q) (.gate t)) (lt : t < q)
    (pe : Pair9 (σ.c[e]'f.swap.dl) (.gate u) w) (pu : ports145 σ.c (.gate u) = 1)
    (hq : q < σ.c.length) (rq : Reads σ.c[q] (.inp i))
    (hj : referencesInput σ.c j = false)
    (reads : ∀ g (hg : g < σ.c.length), g < q → Reads σ.c[g] (.inp i) → g = u ∨ g = e)
    (hc : Coll σ d i j) (hp : p ∈ σ.Fp) (ho : lsig11 σ.c d (σ.dir p) = true) (bit : Bool)
    (hk : k ∈ pairZ145 (sect145 σ (lsig11 σ.c d) p bit)) (mem : k = i ∨ k = j)
    (cheap : cost11 σ (lsig11 σ.c d) p bit ≤ 8) :
    ∃ τ, Inst11 τ ∧ τ.Fp.length < σ.Fp.length ∧
      (∀ v, τ.Dom v → σ.Dom v ∧ lsig11 σ.c d v = bit ∧ circuitOutput τ.c v = circuitOutput σ.c v) ∧
      (∀ l, referencesInput σ.c l = true → l ≠ i → l ≠ j → X11.Atom τ (input11 l)) ∧
      phi11 σ - phi11 τ ≤ 2 := by
  let l := lsig11 σ.c d
  let P := sect145 σ l p bit
  let ρ := cut11 σ l p bit
  have hd := f.lin h
  have lin := linGate_boolLinear11 h.inst.pre.wf hd
  have sub : X11.Sub σ ρ := X11.netCutSub h.inst lin hp ho bit
  have hP : P.Pre := sect145_pre h.inst.pre l hp bit
  have dim : ρ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 l hp bit)
  have phase (v) (hv : ρ.Dom v) := ((cut_dom11 h.inst lin hp ho bit v).mp hv).2
  obtain ⟨r,_,ks,kn,_,cl,_⟩ := expose h hd hp ho bit hk
  have col : colEq145 P.Fp P.dir i j = true := colOfColl h hd hp ho bit hc
  have ci : (cleanSub145 P i).1 = (cleanSub145 P j).1 := by
    have si : i ∈ P.S := hc.1
    have sj : j ∈ P.S := hc.2.1
    rw [cleanSub_fst145,cleanSub_fst145,ite_eq_left si,ite_eq_left sj,
      zeroCol_congr145 _ _ col,rep_congr145 P si col]
  have ck : (cleanSub145 P k).1 = some k :=
    (cl _ (mem.elim (fun eq => eq.symm ▸ hc.1) (fun eq => eq.symm ▸ hc.2.1))).mpr (.inl rfl)
  have either : r = i ∨ r = j := by
    rcases mem with rfl | rfl
    · exact .inr ((cl j hc.2.1).mp (ci.symm.trans ck) |>.resolve_left hc.2.2.1.symm).symm
    · exact .inl ((cl i hc.1).mp (ci.trans ck) |>.resolve_left hc.2.2.1).symm
  have outside (n : Nat) (hn : n ∈ σ.S) (ni : n ≠ i) (nj : n ≠ j) :
      Fixed ρ (input11 n) ∨ ∃ z ∈ ρ.S.erase k, Same ρ (input11 n) (input11 z) := by
    have sn : n ∈ P.S := hn
    by_cases zn : zeroCol145 P.Fp P.dir n = true
    · exact .inl ⟨P.x0 n,fun v hv => dom_zeroCol145 hP.chart hv zn⟩
    have nr : rep145 P n ∈ ρ.S :=
      rep_mem_reps145 P ((mem_nz145 P n).mpr ⟨sn,Bool.eq_false_iff.mpr zn⟩)
    have ne : rep145 P n ≠ k := by
      intro eq
      have same : (cleanSub145 P n).1 = some k := by
        simp only [cleanSub145,ite_eq_left sn,ite_eq_right zn,eq]
      rcases (cl n hn).mp same with nk | nk <;> rcases mem with m | m <;>
        rcases either with s | s <;> omega
    exact .inr ⟨rep145 P n,(List.mem_erase_of_ne ne).mpr nr,kappa145 P n,
      fun v hv => dom_colEq145 hP.chart hv (rep_colEq145 P sn).2⟩
  have det (x y) (hx : ρ.Dom x) (hy : ρ.Dom y)
      (eq : ∀ n ∈ ρ.S, n ≠ k → x n = y n) : x k = y k := by
    have agree (n) (hn : referencesInput σ.c n = true) (ni : n ≠ i) : x n = y n := by
      have nj : n ≠ j := by rintro rfl; rw [hj] at hn; contradiction
      rcases outside n (h.inst.pre.covers n hn) ni nj with ⟨_,ha⟩ | ⟨z,hz,s,ha⟩
      · exact (ha x hx).trans (ha y hy).symm
      obtain ⟨ne,sz⟩ := (List.Nodup.mem_erase_iff sub.inst.pre.Snodup).mp hz
      exact (ha x hx).trans ((congrArg (xor · s) (eq z sz ne)).trans (ha y hy).symm)
    have deq : gv11 σ.c d x = gv11 σ.c d y := by
      rw [gv_cut11 _ _ (phase x hx),gv_cut11 _ _ (phase y hy)]
    have ieq := recoverInput h f pd lt pe pu hq rq reads x y agree deq
    rcases mem with rfl | rfl
    · exact ieq
    rw [dom_colEq145 hP.chart hx (colEq_symm145 col),
      dom_colEq145 hP.chart hy (colEq_symm145 col),ieq]
  obtain ⟨τ,inst,len,keys,price,dom,target⟩ := project sub.inst ks kn det
  change phi11 σ - phi11 ρ ≤ 8 at cheap
  refine ⟨τ,inst,by omega,?_,?_,by omega⟩
  · intro v hv
    have hv' := (dom v).mp hv
    exact ⟨sub.dom v hv',phase v hv',(target v hv).trans (sub.target v hv')⟩
  intro n hn ni nj
  rcases outside n (h.inst.pre.covers n hn) ni nj with ⟨s,ha⟩ | ⟨z,hz,s,ha⟩
  · exact .inl ⟨s,fun v hv => ha v ((dom v).mp hv)⟩
  · exact .inr ⟨z,by rw [keys]; exact hz,s,fun v hv => ha v ((dom v).mp hv)⟩

end C9
