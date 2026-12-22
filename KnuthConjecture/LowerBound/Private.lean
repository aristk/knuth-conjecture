import KnuthConjecture.LowerBound.LinearProof

set_option autoImplicit false
open ValidateWeightedGENormalization (referencesInput)
namespace X11
variable {σ τ : State145}

private abbrev valW (σ : State145) (w : Wire) : S := fun v => wv11 σ.c v w
private def Read (d : GateDef) (w : Wire) := d.lhs = w ∨ d.rhs = w
private def FreeAt (σ τ : State145) (y : Wire) (j : Nat) :=
  Fixed τ (gv11 σ.c j) ∨ ∃ w, wireRefOk j w ∧ w ≠ y ∧
    (∀ i, w = .inp i → referencesInput σ.c i = true) ∧ Same τ (gv11 σ.c j) (valW σ w)

private theorem atomsNet (ht : Sub σ τ) (J : List Nat) (hj : ∀ i ∈ J, i ∈ σ.S) :
    Net τ (J.map input11) J.length := by
  induction J with
  | nil => exact .nil
  | cons i J ih =>
    exact .atom (L := [input11 i]) (ih (fun k hk => hj k (by simp [hk])))
      (ht.atoms (input11 i) (.inr ⟨i, hj i (by simp), false, by simp⟩))
      (by simp [Same]) (List.Perm.refl _)

private theorem save (h : Min11 σ) (ht : Sub σ τ) (hd : τ.Fp.length < σ.Fp.length)
    (hp : phi11 σ - phi11 τ ≤ 6) (y : Wire) (D J : List Nat)
    (hn : D.Nodup) (hb : ∀ j ∈ D, j < σ.c.length)
    (hj : ∀ i ∈ J, i ∈ σ.S)
    (hi : ∀ i, referencesInput σ.c i = true → Wire.inp i ≠ y → i ∈ J)
    (hc : 6 + J.length ≤ D.length + reads145 σ)
    (hy : ∀ k, y = .gate k → k + 1 < σ.c.length)
    (skip : ∀ j ∈ D, Wire.gate j ≠ y → FreeAt σ τ y j)
    (safe : ∀ j (hj : j < σ.c.length), j ∉ D → ¬ Read σ.c[j] y) : False := by
  obtain ⟨I, c, hiS, pc, hcost⟩ := net_pool (atomsNet ht J hj)
  let A (d : Circuit) (n : Nat) := ∀ w, wireRefOk n w → w ≠ y →
    (∀ i, w = Wire.inp i → referencesInput σ.c i = true) → Available τ I d (valW σ w)
  have build (n : Nat) (hl : n ≤ σ.c.length) (L : List Nat) (sub : L ⊆ D)
      (nd : L.Nodup) (bd : ∀ j ∈ L, j < n) (full : ∀ j ∈ D, j < n → j ∈ L) :
      ∃ d : Circuit, Pool τ I d [] ∧ A d n ∧ d.length + I.length + L.length ≤ J.length + n := by
    induction n generalizing L with
    | zero =>
      have e : L = [] := by cases L with
                              | nil => rfl
                              | cons j l => exact (Nat.not_lt_zero _ (bd j (by simp))).elim
      refine ⟨c, ⟨pc.wf, pc.cover, by simp⟩, ?_, by simpa [e] using hcost⟩
      intro w hw ne hr
      cases w with
      | gate j => exact (Nat.not_lt_zero j hw).elim
      | const b => exact fixed_avail ⟨b, fun _ _ => rfl⟩
      | inp i => exact pc.has (input11 i) (List.mem_map.mpr ⟨i, hi i (hr i rfl) ne, rfl⟩)
    | succ n ih =>
      have hnl : n < σ.c.length := hl
      obtain ⟨d, pd, ad, cost⟩ := ih (by omega) (L.erase n)
        (fun _ hm => sub (List.mem_of_mem_erase hm)) (nd.erase _) (by
          intro j hm
          have := bd j (List.mem_of_mem_erase hm)
          have ne : j ≠ n := fun e => nd.not_mem_erase (a := n) (e ▸ hm)
          omega) (fun j hj lt => (List.mem_erase_of_ne (by omega : j ≠ n)).mpr
            (full j hj (by omega)))
      have extend (r : Circuit) (ar : A r n)
          (av : Wire.gate n ≠ y → Available τ I r (gv11 σ.c n)) : A r (n+1) := by
        intro w hw ne hr
        cases w with
        | gate j =>
          by_cases e : j = n
          · subst j
            exact av ne
          change j < n+1 at hw
          exact ar (.gate j) (show j < n by omega) ne hr
        | inp i => exact ar _ trivial ne hr
        | const b => exact ar _ trivial ne hr
      by_cases mem : n ∈ D
      · have len := List.length_erase_of_mem (full n mem (by omega))
        refine ⟨d, pd, extend d ad ?_, by omega⟩
        intro ne
        rcases skip n mem ne with hf | ⟨w, hw, nw, hr, hs⟩
        · exact fixed_avail hf
        · exact (ad w hw nw hr).phase hs
      have ns := safe n hnl mem
      have arg (w) (hw : wireRefOk n w) (hr : Read σ.c[n] w) : Available τ I d (valW σ w) :=
        ad w hw (fun e => ns (e ▸ hr)) (fun i e =>
          referencesInput_of_wire _ _ (List.getElem_mem hnl) i (e ▸ hr : Read σ.c[n] (.inp i)))
      have wf := WFFrom_get 0 σ.c h.inst.pre.wf n hnl
      have pair : Pool τ I d [valW σ σ.c[n].lhs, valW σ σ.c[n].rhs] := by
        refine ⟨pd.wf, pd.cover, ?_⟩
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact arg _ (by simpa using wf.1) (.inl rfl)
        · exact arg _ (by simpa using wf.2) (.inr rfl)
      obtain ⟨g, pg, ag⟩ := pair.appendGate (z := gv11 σ.c n) σ.c[n].fn
        ⟨false, fun v _ => by rw [Bool.xor_false]; exact gv_eval11 h.inst.pre.wf hnl v⟩
      rw [List.erase_of_not_mem (fun e => mem (sub e))] at cost
      exact ⟨_, pg, extend _ (fun w hw ne hr => (ad w hw ne hr).snoc g) (fun _ => ag),
        by simp; omega⟩
  obtain ⟨d, pd, ad, cost⟩ := build _ (Nat.le_refl _) D (fun _ e => e) hn hb (fun _ e _ => e)
  have pos := h.size5.2.1
  let j := σ.c.length - 1
  have eq : circuitOutput σ.c = gv11 σ.c j := funext fun v =>
    getLastD_eq_getD145 _ j (by rw [runCircuitAux_length]; unfold j; omega) false
  have out : Pool τ I d [circuitOutput σ.c] := by
    refine ⟨pd.wf, pd.cover, fun u hu => ?_⟩
    rw [List.mem_singleton.mp hu, eq]
    exact ad (.gate j) (show j < σ.c.length by unfold j; omega)
      (fun e => by have := hy j e.symm; unfold j at this; omega) (by simp)
  have high := h.size5.2.2.2
  obtain ⟨r, hr, wr⟩ := output_pool ht (by omega) hiS out
  have loss := h.loss hr hd
  change (vWeight37 σ : Int) - vWeight37 { τ with c := r } < phi11 σ - phi11 τ at loss
  have e : vWeight37 σ = σ.c.length + reads145 σ := rfl
  omega

private theorem before (h : Min11 σ) {j : Nat} (hj : j < σ.c.length) {w : Wire}
    (hr : Read σ.c[j] w) : wireRefOk j w ∧
    ∀ i, w = .inp i → referencesInput σ.c i = true := by
  refine ⟨?_, fun i e => referencesInput_of_wire _ _ (List.getElem_mem hj) i
    (e ▸ hr : Read σ.c[j] (.inp i))⟩
  have wf := WFFrom_get 0 σ.c h.inst.pre.wf j hj
  rcases hr with e | e
  · rw [← e]; simpa using wf.1
  · rw [← e]; simpa using wf.2

private theorem bypass (h : Min11 σ) {i j : Nat} {y : Wire} (hj : j < σ.c.length)
    (hr : Read σ.c[j] (.gate i)) (ny : ¬ Read σ.c[j] y)
    (hf : Fixed τ (gv11 σ.c i)) : FreeAt σ τ y j := by
  obtain ⟨b, hb⟩ := hf
  have arg {w} (hw : Read σ.c[j] w) (hs : Same τ (gv11 σ.c j) (valW σ w)) :
      FreeAt σ τ y j :=
    .inr ⟨w, (before h hj hw).1, fun e => ny (e ▸ hw), (before h hj hw).2, hs⟩
  rcases hr with e | e
  · rcases evalGate_const_fst_dichotomy σ.c[j].fn b with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact arg (.inr rfl) ⟨t, fun v hv => by
        rw [gv_eval11 h.inst.pre.wf hj, e, wv_gate11, hb v hv, ht]⟩
    · exact .inl ⟨t, fun v hv => by
        rw [gv_eval11 h.inst.pre.wf hj, e, wv_gate11, hb v hv, ht]⟩
  · rcases evalGate_const_snd_dichotomy σ.c[j].fn b with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact arg (.inl rfl) ⟨t, fun v hv => by
        rw [gv_eval11 h.inst.pre.wf hj, e, wv_gate11, hb v hv, ht]⟩
    · exact .inl ⟨t, fun v hv => by
        rw [gv_eval11 h.inst.pre.wf hj, e, wv_gate11, hb v hv, ht]⟩

private theorem other (h : Min11 σ) {m : Nat} (hm : m < σ.c.length) {w : Wire}
    (hp : 2 ≤ ports145 σ.c w) : ∃ k, ∃ hk : k < σ.c.length, k ≠ m ∧ Read σ.c[k] w := by
  have eq := ports_removeAt_eq145 w σ.c m hm
  have ne := (h.operands hm).2
  have pos : 1 ≤ ports145 (removeAt m σ.c) w := by
    split at eq <;> split at eq <;> first | omega | exact (ne (by simp_all)).elim
  obtain ⟨d, hd, hr⟩ := reader_of_ports11 _ _ pos
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  have len := removeAt_length m σ.c hm
  by_cases lt : j < m
  · refine ⟨j, by omega, by omega, ?_⟩
    have e : (removeAt m σ.c)[j] = σ.c[j] := removeAt_get_lt _ _ _ lt (by omega) hj
    rwa [e] at hr
  · refine ⟨j+1, by omega, by omega, ?_⟩
    have e : (removeAt m σ.c)[j] = σ.c[j+1] :=
      removeAt_get_gt σ.c (j+1) m (by omega) (by omega) hj
    rwa [e] at hr

private theorem freshPort (h : Min11 σ) {j : Nat} (hj : j + 1 < σ.c.length)
    {w : Wire} (hr : Read σ.c[j] w) (ne : Wire.gate j ≠ w) :
    ∃ r, ∃ hr : r < σ.c.length, Read σ.c[r] (.gate j) ∧ ¬ Read σ.c[r] w := by
  obtain ⟨d, hd, z, hz, nl, nr⟩ := h.fresh hj
  obtain ⟨r, hr', rfl⟩ := List.getElem_of_mem hd
  have nz : z ≠ w := by rcases hr with e | e <;> rw [← e] <;> assumption
  refine ⟨r, hr', hz.imp And.left And.left, ?_⟩
  rcases hz with ⟨e,f⟩ | ⟨e,f⟩ <;> simp [Read, e, f, ne, nz]

end X11
open X11

/-- Case 8b. The other factor can be a private gate or a private input.
    No ordering of the second reader of H relative to M is needed. -/
theorem Min11.case8b {σ : State145} (h : Min11 σ) {g m : Nat} {y : Wire}
    (hm : m < σ.c.length) (hg : LinGate11 σ.c g)
    (hp : 2 ≤ ports145 σ.c (.gate g)) (hy : ports145 σ.c y = 1)
    (b c : Bool)
    (block : (σ.c[m].lhs = .gate g ∧ σ.c[m].rhs = y ∧ ∀ v, evalGate σ.c[m].fn b v = c) ∨
      (σ.c[m].rhs = .gate g ∧ σ.c[m].lhs = y ∧ ∀ v, evalGate σ.c[m].fn v b = c)) : False := by
  have mg : Read σ.c[m] (.gate g) := block.imp And.left And.left
  have my : Read σ.c[m] y := by
    rcases block with ⟨_, e, _⟩ | ⟨_, e, _⟩
    · exact .inr e
    · exact .inl e
  have gm : g < m := (before h hm mg).1
  have gy : Wire.gate g ≠ y := by intro e; rw [← e] at hy; omega
  have only (j) (hj : j < σ.c.length) (ne : j ≠ m) : ¬ Read σ.c[j] y := by
    intro hr
    have pos := one_le_ports145 (mem_removeAt_idx11 σ.c m j hj ne) hr
    have eq := ports_removeAt_eq145 y σ.c m hm
    rcases my with e | e <;> rw [ite_eq_left e] at eq <;> omega
  obtain ⟨gl, a, ga⟩ := hg.xor
  obtain ⟨⟨t, ht⟩, _, p, hFp, ho, price⟩ := h.branch11 hg hp
  rw [preds11, List.getElem?_eq_getElem gl] at ht
  obtain ⟨nc, diff⟩ := h.operands gl
  obtain ⟨q, z, pair, lower⟩ := (laterPred11 _ _ diff (fun u => (nc u).1)
    (fun u => (nc u).2)).resolve_left (by
      rintro ⟨i,j,e,f⟩
      simp [e,f] at ht)
  have qg : q < g := (before h gl (w := .gate q) (pair.imp And.left And.left)).1
  have gz : Read σ.c[g] z := by
    rcases pair with ⟨_,e⟩ | ⟨_,e⟩
    · exact .inr e
    · exact .inl e
  let e := xor b (gv11 σ.c g (fun _ => false))
  let τ := cut11 σ (lsig11 σ.c g) p e
  have lin := linGate_boolLinear11 h.inst.pre.wf hg
  have sub : Sub σ τ := netCutSub h.inst lin hFp ho e
  have dim : τ.Fp.length < σ.Fp.length := Nat.le_of_eq (cut_dim11 _ hFp e)
  have cost : phi11 σ - phi11 τ ≤ 6 := Int.le_of_eq (price e)
  have fix (v) (hv : τ.Dom v) : gv11 σ.c g v = b := by
    rw [gv_cut11 _ _ ((cut_dom11 h.inst lin hFp ho e v).mp hv).2]
    simp [e]
  have fq : FreeAt σ τ y q := by
    refine .inr ⟨z, ?_, fun eq => only g gl (by omega) (eq ▸ gz), (before h gl gz).2,
      xor b a, ?_⟩
    · cases z with
      | gate i => exact lower i rfl
      | _ => trivial
    intro v hv
    have u := fix v hv
    rw [gv_eval11 h.inst.pre.wf gl, ga] at u
    change gv11 σ.c q v = xor (wv11 σ.c v z) (xor b a)
    rcases pair with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r,wv_gate11] at u <;>
      rw [← u] <;> simp [evalGate, Bool.xor_left_comm, Bool.xor_comm]
  have fm : Fixed τ (gv11 σ.c m) := by
    refine ⟨c, fun v hv => ?_⟩
    rw [gv_eval11 h.inst.pre.wf hm]
    rcases block with ⟨l,_,u⟩ | ⟨l,_,u⟩ <;> rw [l, wv_gate11, fix v hv, u]
  have ml : m + 1 < σ.c.length := by
    apply Nat.lt_of_not_ge
    intro le
    have eq : circuitOutput σ.c = gv11 σ.c m := funext fun v =>
      getLastD_eq_getD145 _ m (by rw [runCircuitAux_length]; omega) false
    have high := h.size5.2.2.2
    exact output_not_fixed sub (by omega) (eq.symm ▸ fm)
  obtain ⟨k, kl, km, kg⟩ := other h hm hp
  obtain ⟨r, rl, rm, nr⟩ := freshPort h ml mg (by simp; omega)
  have gk : g < k := (before h kl kg).1
  have mr : m < r := (before h rl rm).1
  have kr : k ≠ r := fun eq => nr (by subst k; exact kg)
  let D := [q,g,m,k,r]
  have nd : D.Nodup := by simp [D]; omega
  have bd : ∀ j ∈ D, j < σ.c.length := by simp [D]; omega
  have skip : ∀ j ∈ D, Wire.gate j ≠ y → FreeAt σ τ y j := by
    intro j hj _
    simp only [D, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact fq
    · exact .inl ⟨b, fix⟩
    · exact .inl fm
    · exact bypass h kl kg (only _ kl km) ⟨b, fix⟩
    · exact bypass h rl rm (only _ rl (by omega)) fm
  let J := σ.S.filter (referencesInput σ.c)
  have mem (i) (hi : referencesInput σ.c i = true) : i ∈ J :=
    List.mem_filter.mpr ⟨h.inst.pre.covers i hi, hi⟩
  have js (i) (hi : i ∈ J) := (List.mem_filter.mp hi).1
  have len : J.length = reads145 σ := rfl
  have mD : m ∈ D := by simp [D]
  cases y with
  | const u =>
    exact my.elim ((h.operands hm).1 u).1 ((h.operands hm).1 u).2
  | inp i =>
    have mi := mem i ((before h hm my).2 i rfl)
    apply save h sub dim cost (.inp i) D (J.erase i) nd bd
      (fun j hj => js j (List.mem_of_mem_erase hj)) _ _ (by simp) skip
      (fun j hj nj => only _ hj (fun eq => nj (eq ▸ mD)))
    · intro j hj ne
      exact (List.mem_erase_of_ne (show j ≠ i by simpa using ne)).mpr (mem j hj)
    · rw [List.length_erase_of_mem mi]
      have := List.length_pos_of_mem mi
      simp [D]; omega
  | gate u =>
    have um : u < m := (before h hm my).1
    have uq : u ≠ q := by
      intro eq
      subst u
      exact only g gl (by omega) (pair.imp And.left And.left)
    have uk : u ≠ k := by
      intro eq
      subst u
      obtain ⟨s, sl, sk, sn⟩ := freshPort h (j := k) (by omega) kg (by simp; omega)
      exact sn (by
        have es : s = m := Classical.byContradiction (fun ne => only _ sl ne sk)
        subst s
        exact mg)
    have ug : u ≠ g := fun e => gy (congrArg Wire.gate e.symm)
    have un : u ∉ D := by simp [D]; omega
    refine save h sub dim cost (.gate u) (u :: D) J (List.nodup_cons.mpr ⟨un,nd⟩)
      (by simp [D]; omega) js (fun i hi _ => mem i hi) (by simp [D,len])
      (by simp; omega) ?_ (fun j hj nj => only _ hj (fun eq =>
        nj (List.mem_cons_of_mem _ (eq ▸ mD))))
    intro j hj ne
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (ne rfl).elim
    · exact skip j hj ne

/-- Only the shared-factor branch needs the preferred-value hypothesis. -/
theorem Min11.case8 (hB : HBlock11) {σ : State145} (h : Min11 σ) {m g : Nat}
    (hml : m < σ.c.length)
    (hfirst : ∀ j (hj : j < σ.c.length), j < m → ∃ a, σ.c[j].fn = GateFn.xorLike a)
    (a b c0 : Bool) (hfn : σ.c[m].fn = GateFn.andLike a b c0) (w : Wire)
    (hy : (σ.c[m].lhs = Wire.gate g ∧ σ.c[m].rhs = w) ∨
      (σ.c[m].rhs = Wire.gate g ∧ σ.c[m].lhs = w))
    (hg2 : 2 ≤ ports145 σ.c (Wire.gate g))
    (hearly : ∀ y, (σ.c[m].lhs = Wire.gate y ∨ σ.c[m].rhs = Wire.gate y) →
      ports145 σ.c (Wire.gate y) = 2 → g ≤ y) : False := by
  by_cases hw : 2 ≤ ports145 σ.c w
  · exact h.case8a hLinear11 hB hml hfirst a b c0 hfn w hy hg2 hw hearly
  have gm : g < m := (before h hml (w := .gate g) (hy.imp And.left And.left)).1
  have lin := linGate_of_prefix11 h.inst.pre.wf m hfirst g gm (by omega)
  have read : Read σ.c[m] w := by
    rcases hy with ⟨_, e⟩ | ⟨_, e⟩
    · exact .inr e
    · exact .inl e
  have hw1 : ports145 σ.c w = 1 := by
    have := one_le_ports145 (List.getElem_mem hml) read
    omega
  rcases hy with ⟨l,r⟩ | ⟨l,r⟩
  · exact h.case8b hml lin hg2 hw1 a c0 (.inl ⟨l,r, fun v => by
      rw [hfn]; cases a <;> cases b <;> cases c0 <;> cases v <;> rfl⟩)
  · exact h.case8b hml lin hg2 hw1 b c0 (.inr ⟨l,r, fun v => by
      rw [hfn]; cases a <;> cases b <;> cases c0 <;> cases v <;> rfl⟩)
